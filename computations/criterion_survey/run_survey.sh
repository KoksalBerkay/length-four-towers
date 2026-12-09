#!/bin/sh
# Resumable driver for criterion_survey.gp.
# Usage: run_survey.sh DMIN DMAX [UNIT_SECONDS]
# Appends one line per fundamental discriminant to results.tsv next to this
# script; discriminants already present are skipped, so the run can be
# interrupted and restarted without repeating work.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
GP=${GP:-gp}
: "${ABELIANBNF:?set ABELIANBNF to the extracted abelianbnf 1.0 directory}"
UNIT=${3:-300}
TMP=$(mktemp "${TMPDIR:-/tmp}/survey.XXXXXX")
{
  echo "OUT=\"$HERE/results.tsv\"; UNIT=$UNIT; dmin=$1; dmax=$2;"
  cat "$HERE/criterion_survey.gp"
} > "$TMP"
cd "$ABELIANBNF"
nice -n 19 "$GP" -q -s 64000000 -D parisizemax=8000000000 "$TMP" < /dev/null > /dev/null 2>&1
rm -f "$TMP"
