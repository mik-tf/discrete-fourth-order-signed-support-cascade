# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Milestone |
|:--|:--|
| 2026-12-30 | Literature, Lean Zulip archive, and priority checks. |
| 2026-12-30 | Zero-libm C99 certifier (`code/certify_fourth_order_cascade.c`, `code/run_c99.sh`), Python verifier (`code/verify.py`), boundary scan (`code/boundary_scan.py`), and collision-free figures (`code/make_figures.py`). |
| 2026-12-30 | Standalone Lean 4 development (`lean/Challenge.lean`, `lean/FourthOrderCascade/`) built cleanly with `leanchecker` and `_ChallengeMatch` signature check. |
| 2026-12-30 | Manuscript (`paper.md`), companion introduction (`intro/intro.md`), and cross-family refereeing (Rounds 1-4, ACCEPT). |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names, verified by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Why not in Lean/C99 | Checked by independent referee family |
|:--|:--|:--|:--|
| Strict-loss endpoint peak reduction (`m < N` strictly suboptimal) | new | Non-strict reduction (`endpoint_shift_reduction`) is in Lean; strict `m < N` gap `(Delta^2 u_m)^2 >= 1` is elementary prose | ChatGPT (OpenAI) |
| Extremizer uniqueness (`u_k = +/- v_{N-k}` via `E_2(u - v) = 0`) | new | Positivity `bending_energy_pos_of_nonzero` and global lower bound are in Lean; uniqueness assembly is prose | ChatGPT (OpenAI) |
| Branch `C^1` regularity (`(1/C)' = ||v||_1`) and concavity on `[4/35, inf)` | new | Algebraic continuity and exact endpoints verified in C99; derivative and concavity identities are elementary prose | ChatGPT (OpenAI) |
| Proposition 4 (Nonnegative-constrained relaxation gap on `(7/40, 6/23)`) | new | Verified analytically in prose and across exact samples in `verify.py` / `boundary_scan.py` | ChatGPT (OpenAI) |
| Proposition 5 (Small-chain `N = 2..5` restrictions, `N = 6` below `2/25`, and Branch 7 on `[16/223, 4/35)`) | new | Proved analytically via free-coordinate KKT in prose and verified across exact rational samples in `verify.py` | ChatGPT (OpenAI) |
| Classical biharmonic, spline, Lasso path, and GN background (`[GGS10]`, `[Sch73]`, `[Kar68]`, `[ILZ15]`, `[DD02]`, `[Duf49]`, `[Gar51]`, `[MY12]`, `[Szo41]`, `[Gag59]`, `[Nir59]`) | cited | Classical cited background theorems | ChatGPT (OpenAI) |

## Cross-Family Priority Audit

- Priority auditor model family: ChatGPT (OpenAI)
- Adjacent works checked (proof bodies and intermediate estimates beyond title/abstract keyword searches): `[GGS10]` (`doi:10.1007/978-3-642-12245-3`), `[Sch73]` (`doi:10.1137/1.9781611970555`), `[Kar68]` (Stanford Univ. Press, 1968), `[ILZ15]` (`doi:10.1007/s13373-014-0060-8`, `arXiv:1407.0675`), `[DD02]` (`doi:10.1016/S0021-7824(02)01266-7`), `[Duf49]`, `[Gar51]`, `[MY12]` (`arXiv:1205.0079`), `[Szo41]`, `[Gag59]`, `[Nir59]`.
- Audit summary: Inspected the proof bodies and intermediate estimates for adjacent biharmonic Green sign-change theorems, cardinal spline bending tails, variation-diminishing bounds, Fourier/spectral discrete interpolation inequalities, and general Lasso regularization-path estimates.
- Verdict: CLEAR. No cited work contains the fourth-order clamped discrete `L^infty-l1-H^2` six-branch cascade, the disconnected negative island `{0, 1, 2} U {4}` on `[7/40, 6/23)`, or the all-`N >= 6` Bregman-square KKT uniqueness certificate.

## Not done

- No human referee has examined the proof.
- The regime `0 < lambda < 4/35` beyond Branch 7 (`[16/223, 4/35)` for `N >= 7` and `N = 6` down to `lambda = 0`) is not classified.
- Numerical checks in `code/` test finite ranges only and are not part of any proof.
