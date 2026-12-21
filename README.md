# Kernel-Checked Bachoc–Vallentin Tammes Bounds for `N = 7` and `N = 8` on `S²`

Standalone, Mathlib-only Lean 4 (`v4.36.0`) formalization of the Bachoc–Vallentin three-point
semidefinite programming bound on the unit two-sphere $S^2 \subset \mathbb{R}^3$, together with
exact kernel-checked rational and flat natural-number $LDL^\top$ certificates proving both
spherical-code upper bounds:

| Theorem (`Tammes78Challenge.*`) | Statement | Certificate | Classical Optimum |
| --- | --- | --- | --- |
| `tammes7` | Among any `7` unit vectors in `ℝ³`, two distinct vectors satisfy `0.210 ≤ inner ℝ (p i) (p j)` | Degree-12 Bachoc–Vallentin SDP (`A(3, 21/100) ≤ 6`, objective `≈ 6.99833`) | `cos(77.8695°) ≈ 0.210136` (Schütte–van der Waerden 1951) |
| `tammes8` | Among any `8` unit vectors in `ℝ³`, two distinct vectors satisfy `0.2612 ≤ inner ℝ (p i) (p j)` | Degree-7 Bachoc–Vallentin SDP (`A(3, 653/2500) ≤ 7`) | `(2√2 - 1)/7 ≈ 0.261203875` (Schütte–van der Waerden 1951) |
| `sphericalCodeBound_three_tammes7` | Any spherical code `S ⊆ S²` with pairwise inner products `≤ 0.210` satisfies `S.encard ≤ 6` | Same degree-12 certificate | — |
| `sphericalCodeBound_three_tammes8` | Any spherical code `S ⊆ S²` with pairwise inner products `≤ 0.2612` satisfies `S.encard ≤ 7` | Same degree-7 certificate | — |

## Trust Base & Verification Design

- **Zero `sorry`, zero `native_decide`, zero custom axioms:** every audited declaration depends
  strictly on `{propext, Classical.choice, Quot.sound}`. All polynomial identities and
  positive-semidefiniteness $LDL^\top$ checks are verified directly inside the Lean 4 kernel via
  `decide +kernel` (including the flat natural-number PSD checker `BachocVallentinFlatCheck` for
  the degree-12 `N = 7` blocks).
- **Zero custom definitions in `Palomar/Challenge.lean`:** all four target theorems are stated
  purely in terms of standard Mathlib APIs (`EuclideanSpace ℝ (Fin 3)`, `Fin`, `Set.Pairwise`,
  `Set.encard`, `‖·‖`, `inner ℝ`).
- **Memory-bounded build graph:** the heavy certificate verification modules (`Tammes8`,
  `Tammes7Blk1`–`TwoR`, `Tammes7Flat00`–`08`, `Tammes7`) are sequentially ordered via private
  imports so that a standard `lake build` never executes two heavy kernel reductions concurrently,
  keeping peak RSS under ~12 GB on standard 15 GB runners.

## Architecture (56 `MathlibExt.Geometry.Spherical` modules)

- **General Bachoc–Vallentin theory:**
  `BachocVallentin`, `BachocVallentinCircle`, `BachocVallentinKernels`,
  `BachocVallentinAddition`, `BachocVallentinPolyCheck`, `BachocVallentinFlatCheck`,
  `BachocVallentinSphereTwo`.
- **`N = 8` certificate (`A(3, 653/2500) ≤ 7`):**
  `BachocVallentinTammes8Data`, `BachocVallentinTammes8`.
- **`N = 7` certificate (`A(3, 21/100) ≤ 6`):**
  `BachocVallentinTammes7Data1`–`26` + `Data`, `Blk1`, `Blk2`, `Tri`, `TwoP0`–`TwoP2`, `TwoF`,
  `TwoR`, `FlatW`, `Flat00`–`Flat08`, `BachocVallentinTammes7`.
- **Entry points:** `TammesSmall`, `Tammes78`, `Palomar/Challenge.lean`, `Palomar/Solution.lean`,
  `AxiomAudit.lean`.

## Reproduction

```bash
lake exe cache get
python3 check.py
lake build Palomar.Challenge
```

Expect ~75–85 minutes wall-clock time on a standard 4-vCPU runner with peak RAM ≤ 12 GB.

## References

1. K. Schütte and B. L. van der Waerden, *Auf welcher Kugel haben 5, 6, 7, 8 oder 9 Punkte mit
   Mindestabstand Eins Platz?*, Math. Ann. **123** (1951), 96–124,
   [doi:10.1007/BF02054944](https://doi.org/10.1007/BF02054944).
2. C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite
   programming*, J. Amer. Math. Soc. **21** (2008), 909–924,
   [doi:10.1090/S0894-0347-07-00589-9](https://doi.org/10.1090/S0894-0347-07-00589-9).
3. M. Dostert, D. de Laat, and P. Moustrou, *Exact semidefinite programming bounds for packing
   problems*, SIAM J. Optim. **31** (2021), no. 2, 1433–1458,
   [doi:10.1137/20M1351692](https://doi.org/10.1137/20M1351692).
4. H. Cohn, D. de Laat, and N. Leijenhorst, *Optimality of spherical codes via exact semidefinite
   programming bounds*, [arXiv:2403.16874](https://arxiv.org/abs/2403.16874) (2024).
5. M. Jaswal, *The sphere packing problem in dimension 4*, Zenodo,
   [doi:10.5281/zenodo.25255650](https://doi.org/10.5281/zenodo.25255650) (2026) — `tammes7`
   (`0.210`) and `tammes8` (`0.2612`) match the two conjuncts of `TammesValues`.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`). Author: Skyler Niedzielski.
