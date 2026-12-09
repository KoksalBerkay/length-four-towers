#!/bin/sh
# Resumable driver for certify_hits.gp: certifies the hits listed in hits_rank1.gp,
# appending one line per hit to certified.tsv and skipping hits already there.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
GP=${GP:-gp}
: "${ABELIANBNF:?set ABELIANBNF to the extracted abelianbnf 1.0 directory}"
UNIT=${1:-600}
TMP=$(mktemp "${TMPDIR:-/tmp}/certify.XXXXXX")
{ echo "OUT=\"$HERE/certified.tsv\"; UNIT=$UNIT;"; cat "$HERE/hits_rank1.gp" "$HERE/certify_hits.gp"; } > "$TMP"
cd "$ABELIANBNF"
nice -n 19 "$GP" -q -s 64000000 -D parisizemax=8000000000 "$TMP" < /dev/null > /dev/null 2>&1
rm -f "$TMP"
