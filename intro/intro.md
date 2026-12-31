---
title: "When a bent beam sprouts a negative island: an introduction to fourth-order support cascades"
description: "A plain-language introduction to the paper: when a discrete elastic beam is clamped at one end and penalized by total weight, fourth-order bending curvature breaks the maximum principle and creates a disconnected negative island that appears, reconnects, and disappears across six exact rational branches."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "When a bent beam sprouts a negative island"
---

**Abstract.** Picture a flexible ruler clamped horizontally at its left end while the tip on the right is lifted to height one. Raising the ruler gently spreads the bend across many points, keeping bending energy small, whereas keeping the ruler flat until the very tip minimizes its total weight. For a string with only slope energy, the best compromise is always nonnegative and sits on one connected block of active points. For a stiff elastic beam with second-difference bending energy, something far more surprising happens: as the weight penalty decreases, the optimal beam overshoots zero and forms a disconnected negative island separated by an exact zero point before reconnecting and flattening back to nonnegative values. This text explains the six-branch theorem and its quadratic Bregman certificate in plain language, accompanying the research paper that contains the complete proofs.

**Keywords.** Discrete bending energy; fourth-order interpolation; signed support cascade; disconnected negative island; sharp constants.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837438](https://doi.org/10.5281/zenodo.25837438). This text is licensed under CC BY 4.0.*

# From a taut string to a clamped beam {#sec.beam}

Consider $N + 1$ points along a line, numbered $0, 1, \dots, N$, with heights $u_0, u_1, \dots, u_N$. To model a cantilever beam clamped flat at its left end, fix the first two heights at zero:
$$u_0 = u_1 = 0,$$
while leaving the right tip $u_N$ free. Three quantities govern the shape:

- its *peak height* $\|u\|_\infty = \max_{0 \le k \le N} |u_k|$;
- its *total weight* $\|u\|_1 = \sum_{k=0}^N |u_k|$;
- its *discrete bending energy* $E_2(u) = \sum_{k=1}^{N-1} (u_{k+1} - 2u_k + u_{k-1})^2$, which measures curvature rather than slope.

Why does curvature behave so differently from slope? For a taut string whose energy only penalizes slopes $(u_k - u_{k-1})^2$, taking absolute values $|u_k|$ can never increase the energy, so the optimal shape never crosses below zero. For a stiff beam, bending energy penalizes sharp corners in the *slope*. If a positive lobe near the tip tries to drop abruptly to zero, it creates a sharp kink at the landing point; allowing the beam to dip slightly below zero on the far side of an exact zero crossing softens that kink enough to outweigh the small extra $\ell^1$ weight!

# Six branches and a disconnected negative island {#sec.island}

Suppose we minimize $E_2(u) + \lambda \|u\|_1 \|u\|_\infty$ among all nonzero clamped beams of length $N \ge 6$ with peak height $\|u\|_\infty = 1$, where $\lambda \ge 4/35$ controls the penalty on total weight. By symmetry ($u \mapsto -u$), we normalize the optimal profile so its peak at the right tip is positive, $u_N = 1$, and write $C(\lambda)$ for the sharp constant in $\|u\|_\infty^2 \le C(\lambda)(E_2(u) + \lambda \|u\|_1 \|u\|_\infty)$, namely the reciprocal of the minimum normalized cost $E_2(u) + \lambda \|u\|_1$. Measuring positions backwards from the tip via $v_j = u_{N-j}$ ($j = 0, 1, \dots, N$), the optimal shape always peaks at $v_0 = u_N = 1$, vanishes identically for all $j \ge 5$, and follows six exact rational branches:

1. **Pure tip spike ($\lambda \ge 4$):** $v = (1, 0, 0, 0, 0, \dots)$ with sharp constant $C(\lambda) = 1/(1 + \lambda)$.
2. **Two-site positive tip ($2/3 \le \lambda < 4$):** $v_1 = (4 - \lambda)/10 > 0$ activates, while $v_2 = v_3 = v_4 = 0$ (at $\lambda = 4$, $v_1 = 0$).
3. **Three-site positive tip ($6/23 \le \lambda < 2/3$):** $v_2 = (6 - 9\lambda)/28 > 0$ joins $v_1 > 0$ (at $\lambda = 2/3$, $v_2 = 0$).
4. **Disconnected negative island ($7/40 \le \lambda < 6/23$):** Instead of activating $v_3$ next, the fourth-order curvature residual at $j = 4$ crosses $+\lambda$ first! Thus $v_3 = 0$ stays pinned at zero while $v_4 = (-6 + 23\lambda)/158 < 0$ drops strictly below zero on $[7/40, 6/23)$, forming a disconnected negative island $\{0, 1, 2\} \cup \{4\}$.
5. **Reconnected signed support ($2/13 < \lambda < 7/40$):** At $\lambda = 7/40$, $v_3 = 0$, and immediately below $7/40$ the bridge site $v_3 = (14 - 80\lambda)/55$ turns positive, reconnecting $\{0, 1, 2, 3, 4\}$ with $v_3 > 0$ and $v_4 < 0$ on $(2/13, 7/40)$.
6. **Restored nonnegative support ($4/35 \le \lambda \le 2/13$):** At $\lambda = 2/13$ the negative island $v_4$ returns to zero, leaving nonnegative support $\{0, 1, 2, 3\}$ on $[4/35, 2/13]$.

Figure \ref{fig:intro_cascade} plots the sharp constant curve $C(\lambda)$ across all six branches and quantifies how much better the disconnected negative island performs compared with forcing $u \ge 0$ across $[7/40, 6/23]$ (strictly positive on $[7/40, 6/23)$ and vanishing at $6/23$).

![Six-branch sharp constant and negative-island advantage. Left: sharp constant $C(\lambda)$ for $N \ge 6$ across the six rational regimes. Right: percentage improvement of the disconnected negative island over the nonnegative-constrained problem ($u \ge 0$) plotted on $[7/40, 6/23]$ (strictly positive on $7/40 \le \lambda < 6/23$).\label{fig:intro_cascade}](../figures/fig1_signed_cascade.png){width=96%}

<!-- audio-description
Figure 1 shows two panels. Panel (a) plots the decreasing sharp constant C(lambda) across six shaded regime bands on a log lambda scale from 4/35 to 6, marking C(4/35) = 2450/647 and C(4) = 1/5. Panel (b) shows the percentage gain of the signed Branch 4 extremizer over the u >= 0 relaxation across [7/40, 6/23], strictly positive on [7/40, 6/23), reaching +0.107% at lambda = 1/5, and peaking near +0.127% around lambda = 0.190.
-->

Figure \ref{fig:intro_profiles} displays the normalized beam shapes across all six branches and tracks how the bridge site $v_3$ and island site $v_4$ evolve as $\lambda$ decreases.

![Extremizer profiles and the negative-island lifecycle. Left: reverse-indexed profiles $v_j$ ($0 \le j \le 6$) across all six regimes. Right: bridge amplitude $v_3(\lambda)$ and island amplitude $v_4(\lambda)$, illustrating the disconnected negative island on $7/40 \le \lambda < 6/23$ reaching $-1/80$ at $\lambda = 7/40$.\label{fig:intro_profiles}](../figures/fig2_negative_island_profiles.png){width=96%}

<!-- audio-description
Figure 2 displays two panels. Panel (a) plots the reverse-indexed amplitudes v_0 through v_6 for six representative penalty values, showing v_3 = 0 and v_4 < 0 at lambda = 0.20. Panel (b) zooms into v_3(lambda) and v_4(lambda) on [4/35, 0.29], showing the negative island on [7/40, 6/23) separated from the tip by v_3 = 0.
-->

Together these panels illustrate how fourth-order stiffness allows the tail of an optimal beam to dip below zero past an unmoved node before reattaching continuously and flattening out. We now explain why this six-regime pattern remains completely unchanged no matter how long the beam grows.

# Why the proof works for every length $N \ge 6$ {#sec.bregman}

Two simple ingredients turn this six-branch formula into a theorem for arbitrarily long beams $N \ge 6$:

- **Shifting the peak to the tip.** Because $u_0 = u_1 = 0$, if a beam achieves its maximum height at an interior point $m < N$, cutting off the tail past $m$, flipping the overall sign if $u_m < 0$, and padding zeros on the left shifts the peak to $N$ without breaking clamping and strictly lowers the total cost.
- **A finite-range quadratic certificate.** Expanding $E_2(v + \eta) + \lambda \|v + \eta\|_1$ around the six-branch profile $v$ for any nonzero perturbation $\eta = (\eta_0, \dots, \eta_N)$ fixing the tip ($\eta_0 = 0$) and left clamps ($\eta_{N-1} = \eta_N = 0$) leaves a strictly positive quadratic bending remainder $E_2(\eta) > 0$ plus first-order terms $g_j \eta_j + \lambda(|v_j + \eta_j| - |v_j|) \ge 0$, where $g_j$ denotes the fourth-order bending gradient at reverse site $j$. Because $g_j = 0$ identically for every site $j \ge 7$, checking the first six sites certifies global optimality and strict uniqueness for every $N \ge 6$ at once.

On chains of length $N \ge 7$, $g_5$ reaches $+\lambda$ at $\lambda = 4/35$ and nucleates a second negative island at $j = 5$ immediately below $4/35$ (on $[16/223, 4/35)$), continuing the sign-alternating wave cascade.

# Scope and verification {#sec.scope}

The theorems cover finite one-dimensional clamped chains $\{0, \dots, N\}$ ($N \ge 6$) with $u_0 = u_1 = 0$ and $\lambda \ge 4/35$; smaller chains ($N \le 5$) and the nucleation of the next negative wave on $[16/223, 4/35)$ for $N \ge 7$ are proved in the research paper, while the full classification for $0 < \lambda < 4/35$ remains outside scope. In Lean 4 (`lean/FourthOrderCascade/`, audited via `lean/Challenge.lean`), the sharp inequality, witness attainment, non-strict endpoint reduction, supporting identities, and open-interval island sign separation are formalized with zero `sorry` in the proof modules and standard axioms only, while strict endpoint loss, extremizer uniqueness, and regularity are proved analytically; finite instances are corroborated by a zero-`libm` exact rational C99 certifier and 12,000 exact-fraction signed test sequences.

# Concluding remarks {#sec.concluding}

Fourth-order bending energy transforms the monotone, nonnegative support cascade of first-difference slope energies into an oscillatory signed hierarchy. Even on short clamped lattices ($N \ge 6$), the competition between bending smoothness and $\ell^1$ weight creates, reconnects, and absorbs a disconnected negative island within a closed-form six-branch law certified uniformly for all $N \ge 6$ and $\lambda \ge 4/35$.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Filippo Gazzola, Hans-Christoph Grunau, and Guido Sweers, whose analysis of sign-changing clamped biharmonic Green's functions in *Polyharmonic Boundary Value Problems* [GGS10], together with the spline energy theory of Isaac Schoenberg [Sch73], the variation-diminishing framework of Samuel Karlin [Kar68], and the discrete interpolation bounds of Alexei Ilyin, Ari Laptev, and Sergey Zelik [ILZ15], led us to investigate sign-changing support cascades for fourth-order discrete bending energies.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.paper .unnumbered}

The complete proofs, formal Lean 4 statements, and exact rational certificates appear in the accompanying research paper: *Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade and Disconnected Negative Island* (version 1.0, December 2026).

# References {#sec.refs .unnumbered}

- **[GGS10]** F. Gazzola, H.-Ch. Grunau, G. Sweers, *Polyharmonic Boundary Value Problems: Positivity Preserving and Nonlinear Higher Order Elliptic Equations in Bounded Domains*, Lecture Notes in Mathematics, vol. 1991, Springer, Berlin, 2010, doi:10.1007/978-3-642-12245-3.
- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Kar68]** S. Karlin, *Total Positivity, Volume I*, Stanford University Press, Stanford, CA, 1968.
- **[Sch73]** I. J. Schoenberg, *Cardinal Spline Interpolation*, CBMS-NSF Regional Conference Series in Applied Mathematics, no. 12, SIAM, Philadelphia, PA, 1973, doi:10.1137/1.9781611970555.
