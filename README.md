# N2Classification: the catalogue of N=2 superconformal gauge theories in Lean

A Lean 4 formalization of the classification of four-dimensional N=2 gauge theories that are
conformal, due to L. Bhardwaj and Y. Tachikawa
([arXiv:1309.5160](https://arxiv.org/abs/1309.5160)), and of the completeness of the list of
Lagrangian theories with no Higgs branch
([arXiv:2607.08813](https://arxiv.org/abs/2607.08813)).

**Authors.** Siqi Chen, Anirudh Deb and Leonardo Rastelli (C. N. Yang Institute for Theoretical
Physics, Stony Brook University), with Claude.

The Lean library was written by Claude, an AI system developed by Anthropic, working under the
direction of the authors, and the accompanying note was drafted by Claude and revised by the
authors. The contribution of Claude was essential: the formalization would not have been
feasible for us without it. The correctness of the theorems rests on the Lean kernel, not on the
AI system.

## The note

**[Notes/lean_catalogue.pdf](Notes/lean_catalogue.pdf)**: *A Lean formalization of the catalogue
of N=2 superconformal gauge theories*. It presents the catalogue family by family, with
diagrams and complete lists, translates the Lean statements into words, and describes how the
proofs are organised. Its source is [Notes/lean_catalogue.tex](Notes/lean_catalogue.tex).

## What is formalized

The setting is combinatorial. A theory is a gauge algebra, given as a list of simple factors,
and a list of hypermultiplets, each an irreducible representation marked full or half. It is
conformal when the one-loop beta function of every simple factor vanishes. No quantum field
theory is formalized.

### 1. The catalogue of conformal theories

```lean
-- Targets/Catalog.lean
theorem catalogue_iff {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) :
    InCatalogue fs c ↔ (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c
```

For a nonempty list of simple factors and a list of hypermultiplets whose charges connect all
the factors, the matter content is a legitimate conformal one if and only if it lies in the
catalogue. The catalogue consists of seven families:

| family | description |
|---|---|
| one factor | SU(N), USp(2n), SO(N) with rank-uniform matter, plus finite exceptional lists |
| rare | SU(3)×SU(2), G₂×SU(4), SO(9)×USp(6) with special two-factor matter |
| SU(2) world | every factor SU(2), trifundamentals allowed |
| loops | SU(N) necklaces, SO(2n+2)–USp(2n) necklaces, mixed SU(4)/USp(4) necklaces |
| ADE trees | quivers on a finite or affine Dynkin diagram with balanced nodes |
| trunks | SO(8)–USp(6) chains of any length with an exotic end: 330 families |
| sporadic | 265 quiver skeleta, standing for 951 theories |

The one-factor classification is stated separately in `Targets/Families.lean` and in one
theorem per algebra of small rank (`N2Classification/Exceptional.lean`,
`N2Classification/Classical/`).

### 2. Theories with no Higgs branch: the upper bound

```lean
-- Targets/HiggslessMixFin.lean
theorem hl_upper {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c
```

A conformal theory with no continuous flavor symmetry and with n_h ≤ n_v is on an explicit
short list, or it has a Higgs branch. A Higgs branch is exhibited by a witness: an exact
solution of the F-term equations, with entries in ℤ[i], on which a gauge-invariant homogeneous
polynomial is non-zero. The list is that of arXiv:2607.08813: USp(4) with a half-hypermultiplet
in the 16, SU(3)×SU(2) with a half-hypermultiplet in (8,2), the orthosymplectic quivers of
type E₇, E₈ and D_n, and USp(8)×SO(6) with a half-hypermultiplet in the 48, together with the
triality and SO(5) ≅ USp(4) frames of the D_n quivers.

The converse, that the theories on the list have no Higgs branch, is formalized in part, with
classical results of invariant theory entering as named hypotheses
(`Targets/HiggslessConverse.lean`). The note describes exactly what is proved.

## Layout

| path | contents |
|---|---|
| `N2Classification/` | the library |
| `N2Classification/RootData.lean`, `Matter.lean`, `Basic.lean` | root data, dimensions, Dynkin indices, hypermultiplets |
| `N2Classification/Exceptional.lean`, `Classical/`, `Families/` | one simple factor: small ranks and the rank-uniform families |
| `N2Classification/Semisimple/` | several factors: hypermultiplets charged under two or three factors |
| `N2Classification/Quiver/` | the quiver picture: balance, Dynkin shapes, label bounds |
| `N2Classification/Catalogue/` | the catalogue, its soundness and its completeness |
| `N2Classification/Higgsless/` | flavor-free theories, Higgs branch witnesses, the upper bound, the partial converse |
| `Targets/` | the statements of the main theorems (`Catalog.lean`, `HiggslessMixFin.lean`) and of the intermediate results |
| `scripts/census/`, `scripts/lie.py`, `data/census/` | the Python census (exact arithmetic) used to find the lists; not part of the trusted base |
| `Notes/` | the note |

### Reading the sources

The two final theorems are `Targets/Catalog.lean` and `Targets/HiggslessMixFin.lean`. The other
files of `Targets/` and the module headers of the library were written as the work progressed.
Some of their comments describe an intermediate stage, for example a step called "open" that a
later file closes, and some refer to documents, generator scripts and branches of the
development repository that are not included here. The statements of the two final theorems and
the axioms they use (see [Trust](#trust)) are what the note and this page rely on.

## Building

The library has no dependencies; it does not use Mathlib. The Lean version is fixed by
`lean-toolchain` (Lean 4.35.0).

1. Install [elan](https://github.com/leanprover/elan).
2. In the repository root:
   ```
   lake build N2Classification.Higgsless.Cover.SpJ4   # alone first: about 34 GB of memory
   lake build                                         # the library
   lake build Targets                                 # the statements of the main theorems
   ```

Every finite search is checked by the Lean kernel (`decide +kernel`), split over several hundred
files. Our build from a fresh clone, with `LEAN_NUM_THREADS=3` to limit the number of files
compiled in parallel:

| step | wall time | peak memory |
|---|---|---|
| `lake build N2Classification.Higgsless.Cover.SpJ4` | 17 min | 34 GB |
| `lake build` | 8 min | 13 GB |
| `lake build Targets` | 21 min | 12 GB |

Without a limit on the threads, Lean compiles one file per core and the memory use grows
accordingly. `SpJ4` is the only module that needs more than about 13 GB; build it alone, as
above, before the rest. The build prints several thousand warnings (mostly deprecations of
`if_pos`/`if_neg`) and no errors.

A few auxiliary modules are not imported by these targets: further kernel checks of the matrix
models of the representations, one list and some additional Higgs branch witnesses. They are not
used by the two main theorems. To compile them as well (about 8 minutes):

```
lake build N2Classification.Higgsless.Upper.Checks N2Classification.Higgsless.Witness \
  N2Classification.Higgsless.Witness.ExLoop8 N2Classification.Higgsless.Cover.ModelSpin9 \
  N2Classification.Higgsless.Spin6List
```

## Census

The Python scripts in `scripts/census/` enumerate the catalogue independently, in exact
arithmetic; `scripts/lie.py` provides the root data. They need Python 3; `large_typing.py`
also needs `numpy`, `scipy` and `networkx`. `brute.py`, `plateau.py` and `cmp_brute.py`
exchange their results through pickle files in `/tmp`.

## Trust

- There is no `sorry` in the library.
- There is no `native_decide`: the finite searches are evaluated by the kernel.
- The library declares no axiom of its own.

To print the axioms used by the two main theorems, create a file `Axioms.lean` in the repository
root containing

```lean
import Targets.Catalog
import Targets.HiggslessMixFin

#print axioms N2.Catalogue.catalogue_iff
#print axioms N2.Higgsless.hl_upper
```

and run `lake env lean Axioms.lean` after building. Both should report only `propext`,
`Classical.choice` and `Quot.sound`.

## Citing

S. Chen, A. Deb and L. Rastelli, *A Lean formalization of the catalogue of N=2 superconformal
gauge theories* (2026), and this repository.

## License

Apache License 2.0, see [LICENSE](LICENSE).
