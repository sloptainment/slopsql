#!/bin/sh
# Downloads ISO's official SQL:2023 grammar artifacts, unmodified, into iso/.
# They are free to download, but ISO's terms do not allow redistributing them,
# so they are not part of this repository.
set -eu
cd "$(dirname "$0")"
mkdir -p iso
base=https://standards.iso.org/iso-iec/9075
while read -r part ed file; do
    curl -fsSg "$base/-$part/ed-$ed/en/$file" -o "iso/$file"
done <<LIST
2 6 ISO_IEC_9075-2(E)_Foundation.bnf.xml
3 6 ISO_IEC_9075-3(E)_CLI.bnf.xml
4 7 ISO_IEC_9075-4(E)_PSM-schema-definition.sql
4 7 ISO_IEC_9075-4(E)_PSM.bnf.xml
9 5 ISO_IEC_9075-9(E)_MED-schema-definition.sql
9 5 ISO_IEC_9075-9(E)_MED.bnf.xml
10 5 ISO_IEC_9075-10(E)_OLB.bnf.xml
11 5 ISO_IEC_9075-11(E)_Schemata-schema-definition.sql
13 5 ISO_IEC_9075-13(E)_JRT-schema-definition.sql
13 5 ISO_IEC_9075-13(E)_JRT.bnf.xml
14 6 ISO_IEC_9075-14(E)_XML-schema-definition.sql
14 6 ISO_IEC_9075-14(E)_XML.bnf.xml
15 2 ISO_IEC_9075-15(E)_MDA-schema-definition.sql
15 2 ISO_IEC_9075-15(E)_MDA.bnf.xml
16 1 ISO_IEC_9075-16(E)_PGQ-schema-definition.sql
16 1 ISO_IEC_9075-16(E)_PGQ.bnf.xml
LIST
if command -v sha256sum >/dev/null; then sha=sha256sum; else sha="shasum -a 256"; fi
$sha -c iso.sha256
