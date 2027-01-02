//! SQLite's file locks: POSIX record locks on fixed bytes, so that slopsql and SQLite keep out of
//! each other's way on one file.
//!
//! The system drops all of a process's record locks on a file when any handle to it is closed, so
//! one process must not open the same database both here and through SQLite.
use std::fs::File;
use std::io;

const PENDING: i64 = 0x4000_0000;
const RESERVED: i64 = PENDING + 1;
const SHARED: i64 = PENDING + 2;
const SHARED_LEN: i64 = 510;

#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub enum Level { None, Shared, Reserved, Exclusive }

#[cfg(any(target_os = "linux", target_os = "android", target_os = "macos", target_os = "ios", target_os = "freebsd"))]
mod sys {
    use std::fs::File;
    use std::io;
    use std::os::fd::AsRawFd;
    #[cfg(any(target_os = "linux", target_os = "android"))]
    mod c {
        #[repr(C)]
        #[derive(Default)]
        pub struct Flock { pub kind: i16, pub whence: i16, pub start: i64, pub len: i64, pub pid: i32 }
        pub const READ: i16 = 0;
        pub const WRITE: i16 = 1;
        pub const FREE: i16 = 2;
        // the 64-bit forms, which are the plain ones on 64-bit systems
        pub const GET: i32 = if cfg!(target_pointer_width = "64") { 5 } else { 12 };
        pub const SET: i32 = if cfg!(target_pointer_width = "64") { 6 } else { 13 };
    }
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    mod c {
        #[repr(C)]
        #[derive(Default)]
        pub struct Flock { pub start: i64, pub len: i64, pub pid: i32, pub kind: i16, pub whence: i16, #[cfg(target_os = "freebsd")] pub sysid: i32 }
        pub const READ: i16 = 1;
        pub const FREE: i16 = 2;
        pub const WRITE: i16 = 3;
        pub const GET: i32 = if cfg!(target_os = "freebsd") { 11 } else { 7 };
        pub const SET: i32 = if cfg!(target_os = "freebsd") { 12 } else { 8 };
    }
    use c::*;
    extern "C" { fn fcntl(fd: i32, cmd: i32, ...) -> i32; }
    fn call(f: &File, cmd: i32, l: &mut Flock) -> io::Result<()> {
        // SAFETY: the handle is open and `l` is the structure that these two commands take
        if unsafe { fcntl(f.as_raw_fd(), cmd, l as *mut Flock) } == -1 { Err(io::Error::last_os_error()) } else { Ok(()) }
    }
    /// Takes or frees a lock without waiting. `false` if somebody else has it.
    pub fn set(f: &File, how: Option<bool>, start: i64, len: i64) -> io::Result<bool> {
        let kind = match how { None => FREE, Some(false) => READ, Some(true) => WRITE };
        match call(f, SET, &mut Flock { kind, start, len, ..Flock::default() }) {
            Ok(()) => Ok(true),
            // EACCES or EAGAIN
            Err(e) if matches!(e.raw_os_error(), Some(11 | 13 | 35)) => Ok(false),
            Err(e) => Err(e),
        }
    }
    /// Does another process have a lock there?
    pub fn held(f: &File, start: i64, len: i64) -> io::Result<bool> {
        let mut l = Flock { kind: WRITE, start, len, ..Flock::default() };
        call(f, GET, &mut l)?;
        Ok(l.kind != FREE)
    }
}
#[cfg(not(any(target_os = "linux", target_os = "android", target_os = "macos", target_os = "ios", target_os = "freebsd")))]
mod sys {
    use std::fs::File;
    use std::io;
    // without SQLite's locks another program could write at the same time, so refuse
    fn no<T>() -> io::Result<T> { Err(io::Error::new(io::ErrorKind::Unsupported, "SQLite files cannot be locked on this system yet")) }
    pub fn set(_: &File, _: Option<bool>, _: i64, _: i64) -> io::Result<bool> { no() }
    pub fn held(_: &File, _: i64, _: i64) -> io::Result<bool> { no() }
}

/// The lock one connection holds.
pub struct Lock { level: Level }
impl Lock {
    pub fn new() -> Lock { Lock { level: Level::None } }
    pub fn level(&self) -> Level { self.level }
    /// Goes up to `to`, or returns `false` with the lock as it was.
    pub fn up(&mut self, f: &File, to: Level) -> io::Result<bool> {
        if self.level == Level::None && to > Level::None {
            // a writer that waits for readers holds PENDING, which keeps new ones out
            if !sys::set(f, Some(false), PENDING, 1)? { return Ok(false) }
            let got = sys::set(f, Some(false), SHARED, SHARED_LEN);
            sys::set(f, None, PENDING, 1)?;
            if !got? { return Ok(false) }
            self.level = Level::Shared;
        }
        if self.level == Level::Shared && to == Level::Reserved {
            if !sys::set(f, Some(true), RESERVED, 1)? { return Ok(false) }
            self.level = Level::Reserved;
        }
        if self.level < Level::Exclusive && to == Level::Exclusive {
            // from SHARED straight to EXCLUSIVE is for rolling back another's journal
            if !sys::set(f, Some(true), PENDING, 1)? { return Ok(false) }
            if !sys::set(f, Some(true), SHARED, SHARED_LEN)? {
                // once this connection has announced a write it keeps PENDING and tries again
                if self.level == Level::Shared { sys::set(f, None, PENDING, 1)?; }
                return Ok(false);
            }
            self.level = Level::Exclusive;
        }
        Ok(true)
    }
    /// Goes down to SHARED or to nothing.
    pub fn down(&mut self, f: &File, to: Level) -> io::Result<()> {
        if self.level <= to && !(to == Level::Shared && self.level == Level::Shared) { return Ok(()) }
        if to == Level::Shared {
            sys::set(f, Some(false), SHARED, SHARED_LEN)?;
            sys::set(f, None, PENDING, 2)?;
        } else { sys::set(f, None, 0, 0)?; }
        self.level = to;
        Ok(())
    }
    pub fn reserved_elsewhere(&self, f: &File) -> io::Result<bool> { sys::held(f, RESERVED, 1) }
}
