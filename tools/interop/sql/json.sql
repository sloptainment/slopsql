SELECT json('Inf'), json('inf'), json('Infinity'), json('-inf'), json('+Infinity');
SELECT json('NaN');
SELECT json('QNaN'), json('snan'), json('[NaN, -Inf]');
SELECT json_extract(9e999, '$.a'), json_extract(-9e999, '$');
SELECT json('infi');
SELECT json('nanx');
SELECT json('[infinityx]');
SELECT json_valid('Inf'), json_valid('NaN'), json_valid('Inf', 2), json_valid('NaN', 2), json_error_position('[infi]');
SELECT json_type('inf'), json_type('NaN'), json_extract('[NaN]', '$[0]'), json_extract('[-inf]', '$[0]');
SELECT json_valid('{a:1}'), json_valid('{"a":1}'), json_valid('[1,]'), json_valid('[1,]',2), json_valid('{"a":1,}'), json_valid('''x'''), json_valid('"x"');
SELECT json_valid('.5'), json_valid('5.'), json_valid('+5'), json_valid('0x10'), json_valid('05'), json_valid('1e5'), json_valid('"a\x41"'), json_valid('"\u0041"'), json_valid('/* */ 5'), json_valid('5 // x');
SELECT json_valid('5',0);
SELECT json_valid('5',16);
SELECT json_valid('5',NULL), json_valid(NULL,1), json_valid('5',3), json_valid('[1,]',3), json_valid('[1,]',4), json_valid('5',8);
SELECT json_error_position('{"a":1'), json_error_position('[1 2]'), json_error_position('[1,,2]'), json_error_position('{"a" 1}'), json_error_position(''), json_error_position('  '), json_error_position('5 x'), json_error_position('"abc'), json_error_position('{a:b}');
SELECT json_error_position('1.e'), json_error_position('-'), json_error_position('[05]'), json_error_position('{"a":tru}'), json_error_position('é x'), json_error_position('[1,2'), json_error_position('}'), json_error_position('["\q"]');
SELECT json('{a:1,''b'':+.5, c:5.,d:0x1F,}');
SELECT json('"a
b"');
