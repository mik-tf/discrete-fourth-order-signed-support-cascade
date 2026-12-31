# Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade and Disconnected Negative Island

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837438.svg)](https://doi.org/10.5281/zenodo.25837438)

Archived at [doi:10.5281/zenodo.25837438](https://doi.org/10.5281/zenodo.25837438).

For real sequences `u = (u_0, ..., u_N)` (`N >= 6`) satisfying the cantilever clamping condition `u_0 = u_1 = 0`, this research paper establishes the exact sharp constant `C_N(lambda)` and unique extremizer (up to sign and nonzero scaling) of the scale-invariant fourth-order interpolation inequality `||u||_inf^2 <= C_N(lambda)(E_2(u) + lambda ||u||_1 ||u||_inf)` for all `lambda >= 4/35`, where `E_2(u) = sum_{k=1}^{N-1} (u_{k+1} - 2 u_k + u_{k-1})^2`.

## Main results

- **Endpoint peak reduction and N-independence (Theorem 1).** For every `lambda >= 4/35` and every `N >= 6`, `C_N(lambda)` is independent of `N` and uniquely attained at the free tip `u_N = 1` by a reverse-indexed profile `v_j = u_{N-j}` supported within `{0, 1, 2, 3, 4}` (`v_j = 0` for all `j >= 5`) across six exact rational branches whose sharp constant `C(lambda)` transitions with `C^1` regularity at `lambda in {4, 2/3, 6/23, 7/40, 2/13}`.
- **Disconnected negative island.** On `lambda in [7/40, 6/23)`, fourth-order active-set curvature forces an exact zero site `v_3 = 0` separating the main positive support `{0, 1, 2}` from a strictly negative island `v_4 = (-6 + 23 lambda)/158 < 0`. On `(2/13, 7/40)`, `v_3` becomes positive and reconnects the signed support `{0, 1, 2, 3, 4}` before `v_4` vanishes at `2/13` to restore nonnegative support `{0, 1, 2, 3}` on `[4/35, 2/13]`.
- **Global Bregman-square KKT uniqueness (Theorem 2).** Expanding `E_2(v + eta) + lambda ||v + eta||_1` around `v` for any nonzero perturbation `eta` fixing the tip (`eta_0 = 0`) and left clamps (`eta_{N-1} = eta_N = 0`) yields an exact quadratic Bregman excess `E_2(eta) > 0` plus nonnegative subgradient pairings for every `N >= 6`. For `N >= 7`, the bending gradient `g_5` at reverse site `5` reaches `+lambda` at `lambda = 4/35` and nucleates a second negative wave at `j = 5` on `[16/223, 4/35)`.

Finite one-dimensional clamped chains (`u_0 = u_1 = 0`, `N >= 6`) and the parameter regime `lambda >= 4/35` define the scope of the main theorem; the full regime `0 < lambda < 4/35` is briefly documented near `4/35` and left open in general.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-fourth-order-signed-support-cascade.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with `Challenge.lean` audit boundary |
| `code/` | zero-libm C99 certifier, 50-digit Python verifier, and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of checks, dual-GCC C99 parity, Lean build, and file checksums |
| `PROVENANCE.md` | how the paper was made, unformalized-prose inventory, and priority audit |

## Verification

```text
pip install -r code/requirements.txt
make check      # exact Fraction + 50-digit mpmath + 12,000 signed trials
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan, FMA=0, 4/4 mutants)
make figures    # redraws all three collision-free figures
make pdf        # compiles paper.pdf and intro/intro.pdf via mdtexpdf
make lean       # builds Lean 4 project on Mathlib v4.36.0
```

The Lean 4 proof library (`lean/FourthOrderCascade/`, audited via the statement-only file `lean/Challenge.lean`) builds cleanly with zero `sorry` in proof modules and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), proving `subgradient_nonneg`, `bending_bregman_identity`, `bending_energy_pos_of_nonzero`, non-strict `endpoint_shift_reduction`, `six_branch_exact_kkt`, `six_branch_attains`, and `negative_island_strict`. Strict loss for `m < N`, extremizer uniqueness, `C^1` regularity, and Propositions 4-5 are proved in `paper.md`.

## Cite as

Michaël Perreault, *Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade and Disconnected Negative Island*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean project are licensed under the MIT License (`LICENSE`).
