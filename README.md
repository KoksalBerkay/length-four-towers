# Class field towers of length four

**Class field towers of length four and the maximal unramified extensions of four imaginary quadratic fields**
Köksal Berkay Denktaş · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25014586.svg)](https://doi.org/10.5281/zenodo.25014586)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

[Paper (PDF)](<paper/K.B. Denktas - Class field towers of length four and the maximal unramified extensions of four imaginary quadratic fields.pdf>) · [LaTeX source](paper/length-four-towers.tex) · [Lean 4 formalization](lean/) · [PARI/GP scripts](computations/)

---

This repository contains a paper on Hilbert class field towers of imaginary quadratic fields, together with the Lean 4 formalization of its group theory and the PARI/GP scripts behind every computation in it.

## Main results

| Field | Result | Hypothesis |
|---|---|---|
| K = ℚ(√−249), d<sub>K</sub> = −996 | [K<sub>ur</sub> : ℚ] = 576 and Gal(K<sub>ur</sub>/K) ≅ T<sub>96</sub> × C<sub>3</sub>; the tower has length exactly 4 | GRH |
| ℚ(√−249) | An explicit unramified extension EH/K with that group, a degree-32 defining polynomial, and tower length at least 4 | none |
| K′ = ℚ(√−1147) | Gal(K′<sub>ur</sub>/K′) ≅ GL<sub>2</sub>(𝔽<sub>3</sub>) × C<sub>3</sub>; the tower has length exactly 4 | GRH |
| ℚ(√−1147) | An explicit degree-16 polynomial and tower length at least 4 | none |
| ℚ(√−1311) and ℚ(√−341), d<sub>K</sub> = −1311, −1364 | [K<sub>ur</sub> : ℚ] = 1344 and Gal(K<sub>ur</sub>/K) ≅ T<sub>96</sub> × C<sub>7</sub>; the tower has length exactly 4 | GRH |
| ℚ(√−1311), ℚ(√−341) | An explicit unramified extension EH/K with that group, degree-32 polynomials, and tower length at least 4 | none |
| Any number field K | A criterion for tower length at least 4 from one unramified S<sub>4</sub>-type extension and the parity of one class number (Theorem 4) | none |
| All 611 imaginary quadratic fields with \|d<sub>K</sub>\| ≤ 2000 | The criterion proves tower length at least 4 for −856, −996, −1147, −1311, −1364, −1403, −1415, −1419, −1643, −1668 | none |

The discriminant −996 was the only composite entry left open in Yamamura's tables of imaginary quadratic fields with |d<sub>K</sub>| < 1000. GRH here means the Generalized Riemann Hypothesis for Dedekind zeta functions; it is used only for the discriminant bounds and for the class groups of the top fields (degree 96 for −1147, degree 192 for −1311 and −1364).

**New in version 2.0.0.**

- The maximal unramified extensions of ℚ(√−1311) and ℚ(√−341) are determined under GRH (Section 9 of the paper). The degree caps leave a kernel of order up to 17 and 29, which may be prime to the order of the group. The maximality proof combines the arguments for −996 and −1147 with an orbit argument for the C<sub>7</sub>-action, and is formalized in `lean/Yamamura1311.lean`.
- On 12 December 2026 OpenAI posted a [claimed proof](https://github.com/openai/math) of exactly the GRH used here, with a Lean proof of the statement. It has not yet been refereed. If it is correct, every GRH row above holds unconditionally. The paper keeps GRH as a stated hypothesis and explains which uses the claimed proof covers in the note added in revision in Section 1.

## Repository layout

```
paper/
  K.B. Denktas - Class field towers ... .pdf   compiled paper
  length-four-towers.tex                       LaTeX source
  length-four-towers-figure.tex                TikZ figure
lean/                                          Lean 4 formalization (50 audited declarations)
  YamamuraSupport.lean                         criterion (Theorem 4) and supporting group theory
  Yamamura996*.lean                            the d = -996 group models, degree and identification
  Yamamura1147.lean                            the d = -1147 maximality argument
  Yamamura1311.lean                            the d = -1311, -1364 maximality argument
  AxiomAudit.lean, check.sh                    build and axiom audit
computations/                                  PARI/GP verification scripts
  yamamura_996_*.gp, yamamura_1147_*.gp        the two main fields
  yamamura_1311_1364_*.gp                      the fields of Section 9
  yamamura_856_criterion_check.gp              the criterion for d = -856
  criterion_survey/                            the search over |d_K| <= 2000 (Section 8), with results
```

Appendix A of the paper maps every result to its Lean declaration or script.

## Reproducing the results

### Lean

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.31.0) and the Mathlib revision are pinned in `lean/lean-toolchain` and `lean/lakefile.toml`.

```sh
cd lean
lake exe cache get     # download prebuilt Mathlib
./check.sh             # build, then audit every declaration in AxiomAudit.lean
```

The audit ends with `AXIOM AUDIT OK (50 declarations; only propext, Classical.choice, Quot.sound)`. No declaration uses `sorry`.

### PARI/GP

Requires [PARI/GP](https://pari.math.u-bordeaux.fr/) 2.19.1. The fast checks run directly:

```sh
gp -q computations/yamamura_996_verify.gp        # under a second
gp -q computations/yamamura_1147_verify.gp       # about 15 seconds
gp -q computations/yamamura_1147_poitou_bound.gp # the GRH degree cap for -1147
gp -q computations/yamamura_1147_galois_verify.gp  # a few minutes
gp -q computations/yamamura_1311_1364_poitou_bound.gp            # the GRH degree caps for -1311, -1364 (and the five open fields)
gp -q -D parisizemax=4000000000 computations/yamamura_1311_1364_verify.gp   # about 30 seconds
```

The unconditional certificates for the larger class groups use Aurel Page's [`abelianbnf`](https://www.normalesup.org/~page/Recherche/Logiciels/logiciels-en.html) 1.0. These scripts read `abelianbnf.gp`, so run them from the extracted `abelianbnf` directory:

```sh
cd /path/to/abelianbnf
gp -q -s 64000000 -D parisizemax=8000000000 /path/to/repo/computations/yamamura_996_norm_verify.gp   # about a minute
gp -q -s 64000000 -D parisizemax=8000000000 /path/to/repo/computations/yamamura_1147_norm_verify.gp  # about two minutes
gp -q -s 64000000 -D parisizemax=8000000000 /path/to/repo/computations/yamamura_856_criterion_check.gp
DK=-1311 gp -q -s 64000000 -D parisizemax=12000000000 /path/to/repo/computations/yamamura_1311_1364_norm_verify.gp
DK=-1364 gp -q -s 64000000 -D parisizemax=12000000000 /path/to/repo/computations/yamamura_1311_1364_norm_verify.gp
```

The last two compute Cl(K<sub>1</sub>) = C<sub>3</sub> with its certificate and Cl(E) = C<sub>7</sub> under GRH; the run takes about 45 minutes for −1311 and about 7 hours for −1364, most of it the certificate (set `NOCERT=1` to skip it; the run then takes about 25 minutes). The field E has degree 192, where `galoisinit` runs out of memory, so the script passes `abelianbnf` the Galois group from `galoissplittinginit`. It does this by changing one line of `abgaloisanalysis` from your local `abelianbnf.gp` at run time; see the comment at the top of the script.

### The search over |d<sub>K</sub>| ≤ 2000

```sh
export ABELIANBNF=/path/to/abelianbnf
computations/criterion_survey/run_survey.sh 3 2000    # resumable; one line per field in results.tsv
computations/criterion_survey/run_certify.sh          # certifies the ten hits, about six minutes
```

`run_survey.sh` skips fields already in `results.tsv`, so an interrupted run resumes where it stopped. The repository already contains the full `results.tsv` and `certified.tsv`; see `computations/criterion_survey/README.md`.

## Citation

```bibtex
@misc{Denktas2026LengthFour,
  author = {Denkta{\c{s}}, K{\"o}ksal Berkay},
  title  = {Class field towers of length four and the maximal unramified extensions of four imaginary quadratic fields},
  year   = {2026},
  version = {2.0.0},
  doi    = {10.5281/zenodo.25014586},
  url    = {https://github.com/KoksalBerkay/length-four-towers}
}
```

## Use of AI tools

AI tools were used in this work; the final section of the paper states how.

## License

Everything in this repository (the paper, the Lean formalization, the scripts and the data) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [LICENSE](LICENSE). You may reuse and adapt it, provided you give appropriate credit by citing the paper as above.
