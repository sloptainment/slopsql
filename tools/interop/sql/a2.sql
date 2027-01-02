SELECT 0.1+0.2||'', 1e15||'', 1e14||'', 123456789012345678.0||'', 1e-5||'', 0.0001||'', 1e300||'', 9e999||'', -0.0||'', 1/3.0||'', 100.0||'', 2.5e-7||'';

SELECT 0.1+0.2, CAST(1e16 AS TEXT), 1234567.891||'', 5e-324||'', 1.7976931348623157e308||'', 0.30000000000000004||'';

SELECT 5/0, 5%0, 5.0/0, 7%-3, -7/2, 5.5%2, 9223372036854775807+1, -(-9223372036854775807-1), '5'+1, 'abc'+1, '12abc'*2, '1e2'+0, x'31'+1;

SELECT 1<2, 1='1', '1'=1, 'a'='A', 'a'='A' COLLATE NOCASE, 1 IS NULL, NULL IS NULL, 1 IS TRUE, 2 IS TRUE, 'a' < 1, x'00' > 'z';

SELECT typeof(5/2), typeof(5/2.0), typeof('1'+1), typeof(1 AND 2), typeof(CAST('12.5' AS INTEGER)), CAST('12.5' AS NUMERIC), CAST('12.0' AS NUMERIC), CAST(1e30 AS INTEGER), CAST('abc' AS REAL), CAST(x'414243' AS TEXT), CAST(3.0 AS TEXT), CAST('0x10' AS INTEGER), 0x10;

SELECT 1<<3, 1<<-1, 1<<64, -1>>1, ~5, 6&3, 6|3, 'a'||1||NULL, 'a'||1;

SELECT sqlite_version(), substr('hello',0), substr('hello',-3,2), substr('hello',2,-1), round(2.5), round(-2.5), round(2.675,2), abs(-5), abs('-3'), max(1,'a'), min(3,2), hex('a'), quote(1.5), quote(x'01'), unicode('€'), char(65,66), trim('  a '), ltrim('xxa','x'), replace('aaa','a','b'), instr('abc','c'), length('€'), length(x'0102'), upper('aé');

SELECT printf('%d|%5d|%-5d|%05d|%+d|%,d|%x|%X|%o|%c|%s|%.2s|%10.3f|%e|%g|%G|%q|%Q|%w|%%', 1,2,3,4,5,1234567,255,255,8,'abc','str','abcdef',3.14159,12345.678,0.0001,1e20,'it''s','it''s','a"b');

SELECT date('now') IS NOT NULL, date('2026-01-31','+1 month'), datetime(0,'unixepoch'), time('12:34:56.789'), strftime('%Y-%m-%d %H:%M:%f %j %w %W %s %J','2026-05-04 01:02:03.5'), julianday('2026-05-04'), date('2026-05-04','weekday 0'), date('2026-05-04','start of month','-1 day'), unixepoch('2026-01-01'), timediff('2026-01-01','2025-12-25');

SELECT 1 AS a, 2 b, 3, 'x' || 'y', (SELECT 1), count(*);

SELECT 'abc' LIKE 'A%', 'abc' GLOB 'A*', 'a%c' LIKE 'a\%c' ESCAPE '\', NULL LIKE 'a', 12 LIKE '1%', 'ab' GLOB '[a-c]?', 'é' LIKE 'É';

SELECT 1 IN (), NULL IN (), 1 NOT IN (2,NULL), (1,2)=(1,2), (1,2)<(1,3), 1 BETWEEN 0 AND 2, CASE 1 WHEN 1 THEN 'a' END, CASE WHEN 0 THEN 1 END, iif(1,2,3), nullif(1,1), coalesce(NULL,2);

SELECT 1.0, 1e2, .5, 5., 1_000, 9223372036854775808, -9223372036854775808, 'a' 'b';

SELECT "nosuch";

SELECT nosuch;

SELECT * FROM nosuch;

SELECT 1 +;

SELECT abs();

SELECT nofn(1);

VALUES (1,2),(3,4);

SELECT group_concat(x,'-'), sum(x), total(x), avg(x), count(x), min(x), max(x), typeof(sum(x)) FROM (SELECT 1 x UNION ALL SELECT 2);

SELECT sum(x), avg(x), total(x), count(*), group_concat(x) FROM (SELECT 1 x) WHERE 0;

