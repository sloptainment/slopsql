/* Goes between a database and the C library. Writes down all that is done to files whose path
 * starts with $SHIM_FOR in $SHIM_LOG, and makes the calls from number $SHIM_FAIL on fail. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#define REAL(f) ({ static __typeof__(&f) r; if (!r) r = dlsym(RTLD_NEXT, #f); r; })
static int out = -1, kind, reads;
static long fail_at = -1, many = 1, calls;
static const char *ours;
static char names[1024][512];
static void __attribute__((constructor)) start(void) {
  const char *s;
  ours = getenv("SHIM_FOR");
  if ((s = getenv("SHIM_LOG"))) { out = syscall(SYS_openat, AT_FDCWD, s, O_WRONLY | O_CREAT | O_TRUNC, 0644); int d = syscall(SYS_fcntl, out, F_DUPFD_CLOEXEC, 900); if (d >= 0) { syscall(SYS_close, out); out = d; } }
  if ((s = getenv("SHIM_FAIL"))) fail_at = atol(s);
  if ((s = getenv("SHIM_MANY"))) many = atol(s);
  if ((s = getenv("SHIM_KIND"))) kind = atoi(s);
  if ((s = getenv("SHIM_READS"))) reads = atoi(s);
}
static int mine(const char *p) { return ours && p && !strncmp(p, ours, strlen(ours)); }
/* Is it this call's turn to fail? */
static int fails(void) { if (fail_at < 0) return 0; long n = __sync_add_and_fetch(&calls, 1); return n >= fail_at && n < fail_at + many; }
static void note(char op, const char *name, uint64_t at, const void *b, uint32_t n) {
  if (out < 0) return;
  uint32_t l = strlen(name);
  struct { char op; } h = { op };
  struct iovec v[6] = { { &h, 1 }, { &l, 4 }, { (void *)name, l }, { &at, 8 }, { &n, 4 }, { (void *)b, b ? n : 0 } };
  syscall(SYS_writev, out, v, 6);
}
static const char *of(int fd) { return fd >= 0 && fd < 1024 && names[fd][0] ? names[fd] : 0; }

static int opened(const char *p, int flags, mode_t m) {
  int is = mine(p), was = is && syscall(SYS_faccessat, AT_FDCWD, p, F_OK) == 0;
  if (is && (flags & (O_CREAT | O_TRUNC)) && !strstr(p, "-shm") && fails()) { errno = kind == 1 ? ENOSPC : EIO; return -1; }
  int fd = syscall(SYS_openat, AT_FDCWD, p, flags, m);
  if (fd >= 0 && fd < 1024) {
    names[fd][0] = 0;
    if (is && !strstr(p, "-shm")) strncpy(names[fd], p, 511);
    else if (flags & O_DIRECTORY || (ours && strlen(p) < strlen(ours) && !strncmp(p, ours, strlen(p)))) { struct stat s; if (!fstat(fd, &s) && S_ISDIR(s.st_mode)) strcpy(names[fd], "/"); }
    if (of(fd) && names[fd][1]) { if (!was) note('C', p, 0, 0, 0); else if (flags & O_TRUNC) note('T', p, 0, 0, 0); }
  }
  return fd;
}
#define MODE mode_t m = 0; if (flags & (O_CREAT | O_TMPFILE)) { va_list a; va_start(a, flags); m = va_arg(a, int); va_end(a); }
int open(const char *p, int flags, ...) { MODE return opened(p, flags, m); }
int open64(const char *p, int flags, ...) { MODE return opened(p, flags, m); }
int openat(int d, const char *p, int flags, ...) { MODE if (d == AT_FDCWD || *p == '/') return opened(p, flags, m); int fd = syscall(SYS_openat, d, p, flags, m); if (fd >= 0 && fd < 1024) names[fd][0] = 0; return fd; }
int openat64(int d, const char *p, int flags, ...) { MODE if (d == AT_FDCWD || *p == '/') return opened(p, flags, m); int fd = syscall(SYS_openat, d, p, flags, m); if (fd >= 0 && fd < 1024) names[fd][0] = 0; return fd; }
int close(int fd) { if (fd >= 900 && fd == out) return 0; if (fd >= 0 && fd < 1024) names[fd][0] = 0; return syscall(SYS_close, fd); }

static ssize_t put(int fd, const void *b, size_t n, off_t at, int move) {
  const char *p = of(fd);
  if (fd == 1) note('M', "", 0, b, n);
  if (p && p[1] && fails()) {
    /* half of it gets there */
    if (kind == 2 && n > 1) { ssize_t k = syscall(SYS_pwrite64, fd, b, n / 2, at); if (k > 0) { note('W', p, at, b, k); if (move) syscall(SYS_lseek, fd, k, SEEK_CUR); } fail_at = calls + 1; return k; }
    errno = kind == 1 ? ENOSPC : EIO;
    return -1;
  }
  ssize_t k = move ? syscall(SYS_write, fd, b, n) : syscall(SYS_pwrite64, fd, b, n, at);
  if (p && p[1] && k > 0) note('W', p, at, b, k);
  return k;
}
ssize_t write(int fd, const void *b, size_t n) { return put(fd, b, n, of(fd) ? syscall(SYS_lseek, fd, 0, SEEK_CUR) : 0, 1); }
ssize_t pwrite(int fd, const void *b, size_t n, off_t at) { return put(fd, b, n, at, 0); }
ssize_t pwrite64(int fd, const void *b, size_t n, off64_t at) { return put(fd, b, n, at, 0); }
static ssize_t get(int fd, void *b, size_t n, off_t at, int move) {
  const char *p = reads ? of(fd) : 0;
  if (p && p[1] && fails()) { errno = EIO; return -1; }
  return move ? syscall(SYS_read, fd, b, n) : syscall(SYS_pread64, fd, b, n, at);
}
ssize_t read(int fd, void *b, size_t n) { return get(fd, b, n, 0, 1); }
ssize_t pread(int fd, void *b, size_t n, off_t at) { return get(fd, b, n, at, 0); }
ssize_t pread64(int fd, void *b, size_t n, off64_t at) { return get(fd, b, n, at, 0); }
static int cut(int fd, off_t n) {
  const char *p = of(fd);
  if (p && p[1] && fails()) { errno = EIO; return -1; }
  int r = syscall(SYS_ftruncate, fd, n);
  if (p && p[1] && !r) note('T', p, n, 0, 0);
  return r;
}
int ftruncate(int fd, off_t n) { return cut(fd, n); }
int ftruncate64(int fd, off64_t n) { return cut(fd, n); }
static int settle(int fd, int nr) {
  const char *p = of(fd);
  if (p && fails()) { errno = EIO; return -1; }
  int r = syscall(nr, fd);
  if (p && !r) note(p[1] ? 'S' : 'D', p, 0, 0, 0);
  return r;
}
int fsync(int fd) { return settle(fd, SYS_fsync); }
int fdatasync(int fd) { return settle(fd, SYS_fdatasync); }
int unlink(const char *p) {
  if (mine(p) && !strstr(p, "-shm") && fails()) { errno = EIO; return -1; }
  int r = syscall(SYS_unlinkat, AT_FDCWD, p, 0);
  if (mine(p) && !r) note('U', p, 0, 0, 0);
  return r;
}
static int named(const char *a, const char *b) {
  if (mine(a) && fails()) { errno = EIO; return -1; }
  int r = syscall(SYS_renameat2, AT_FDCWD, a, AT_FDCWD, b, 0);
  if (mine(a) && !r) { note('R', a, 0, b, strlen(b)); for (int i = 0; i < 1024; i++) if (!strcmp(names[i], a)) strncpy(names[i], b, 511); }
  return r;
}
int rename(const char *a, const char *b) { return named(a, b); }
