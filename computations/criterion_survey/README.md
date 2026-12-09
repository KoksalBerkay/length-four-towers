# Survey of Theorem 4 over imaginary quadratic fields with |d_K| <= 2000

Section 8 of the paper in `paper/`.

All scripts need PARI/GP 2.19.1 and Aurel Page's `abelianbnf` 1.0. The drivers
use `gp` from the PATH (override with `GP=...`) and need `ABELIANBNF` set to the
extracted `abelianbnf` directory.

- `run_survey.sh DMIN DMAX [UNIT]` runs `criterion_survey.gp` over the
  fundamental discriminants -DMAX..-DMIN. One line per field is appended to
  `results.tsv`; fields already present are skipped, so an interrupted run
  resumes where it stopped. Each field has a time limit of UNIT seconds
  (default 300); a field that hits it is recorded as an alarm line and can be
  retried by deleting that line.
- `run_certify.sh` certifies the hits whose Cl(F) has 2-rank 1 (listed in
  `hits_rank1.gp`) without GRH, writing `certified.tsv` (resumable the same way).
- `galois_invariant_check.gp`: the GRH computation for d_K = -1219.
- `reduction_check.gp`: the degree-48 test through F0 = MK, used for the
  undecided fields -1023, -1416, -1748, -1771, -1876 (inconclusive for them);
  `reduction_results.tsv` holds its output, with -856, -996, -771 and -1219
  as controls.
