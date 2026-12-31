---
title: "Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade and Disconnected Negative Island"
description: "We determine the exact sharp constant and unique six-branch signed extremizer of the discrete fourth-order L-infinity-l1-H2 cantilever inequality for N at least 6 and lambda at least 4/35, revealing a disconnected negative island on [7/40, 6/23) proved optimal via a Bregman-square KKT identity; the inequality, attainment, and island sign are formalized in Lean 4."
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
header_title: "Discrete fourth-order signed support cascade"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On the finite lattice $\{0, 1, \dots, N\}$ ($N \ge 6$) with cantilever clamping $u_0 = u_1 = 0$ and discrete bending energy $E_2(u) := \sum_{k=1}^{N-1} (u_{k+1} - 2u_k + u_{k-1})^2$, we establish the exact sharp constant $C_N(\lambda)$ and unique extremizer in $\|u\|_\infty^2 \le C_N(\lambda)(E_2(u) + \lambda \|u\|_1 \|u\|_\infty)$ for every $\lambda \ge 4/35$. Unlike the second-order discrete $L^\infty$-$\ell^1$-$H^1$ problem, where a discrete maximum principle enforces nonnegativity and connected support, fourth-order curvature destroys sign preservation: $C_N(\lambda)$ is independent of $N$ for all $N \ge 6$ and is attained uniquely at the free endpoint $u_N = 1$ by a reverse-indexed profile $v_j = u_{N-j}$ supported within $\{0, 1, 2, 3, 4\}$ across six exact rational branches whose sharp constant $C(\lambda)$ transitions with $C^1$ regularity at $\lambda \in \{4, 2/3, 6/23, 7/40, 2/13\}$. On $[7/40, 6/23)$, the extremizer exhibits a disconnected negative island $\{0, 1, 2\} \cup \{4\}$ with $v_3 = 0$ and $v_4 = (-6 + 23\lambda)/158 < 0$, which reconnects on $(2/13, 7/40)$ and vanishes at $2/13$ to restore nonnegative support $\{0, 1, 2, 3\}$ on $[4/35, 2/13]$. Global optimality and strict uniqueness are proved analytically via an exact discrete Bregman-square subgradient identity; the sharp inequality, witness attainment, non-strict endpoint reduction, supporting identities, and open-interval island sign separation are formalized in Lean 4, and finite instances are checked in zero-`libm` C99.

**Keywords.** Discrete Gagliardo-Nirenberg inequality; fourth-order bending energy; discrete biharmonic operator; signed support cascade; disconnected negative island; Bregman identity.

**MSC 2020.** 26D10 (primary); 39A12, 46E35, 49K21 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837438](https://doi.org/10.5281/zenodo.25837438). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Setting and main results {#sec.results}

Let $N \ge 6$ be an integer and consider real sequences $u = (u_0, u_1, \dots, u_N) \in \mathbb{R}^{N+1}$ satisfying the discrete cantilever clamping condition
$$u_0 = u_1 = 0, \tag{1}$$
with a free right endpoint $u_N$. Define the discrete $\ell^\infty$ norm, the discrete $\ell^1$ norm, and the fourth-order discrete bending energy by
$$\|u\|_\infty := \max_{0 \le k \le N} |u_k|, \qquad \|u\|_1 := \sum_{k=0}^N |u_k|, \qquad E_2(u) := \sum_{k=1}^{N-1} (u_{k+1} - 2u_k + u_{k-1})^2. \tag{2}$$
Because $u_0 = u_1 = 0$, the homogeneous quadratic inequality $E_2(u) = 0$ forces $u_k$ to be affine and hence identically zero on $\{0, \dots, N\}$, so $E_2(u) > 0$ and $\|u\|_1 \ge \|u\|_\infty > 0$ for every nonzero clamped sequence $u$.

We study the sharp, scale-invariant fourth-order interpolation inequality
$$\|u\|_\infty^2 \le C_N(\lambda)\bigl(E_2(u) + \lambda \|u\|_1 \|u\|_\infty\bigr), \qquad \lambda \ge \frac{4}{35}. \tag{3}$$
In the second-order analogue with $u_0 = 0$ and Dirichlet energy $E_1(u) = \sum_{k=1}^N (u_k - u_{k-1})^2$, replacing $u_k$ by $|u_k|$ never increases $E_1(u)$ and the discrete maximum principle forces every extremizer to be nonnegative with connected active support $\{N - s + 1, \dots, N\}$ stepping monotonically one site at a time across $\lambda_s = 4/(s(s+1))$. By contrast, replacing $u$ by $|u|$ can strictly increase the second-difference bending energy $E_2(u)$, and sign-changing oscillations are energetically favored even for $\ell^1$-penalized $\ell^\infty$ interpolation.

To state the main classification cleanly, index sequences backwards from the free tip via $v_j := u_{N-j}$ ($0 \le j \le N$), so that $v_0 = u_N$ and clamping reads $v_{N-1} = v_N = 0$. Our first theorem gives the exact $N$-independent sharp constant $C(\lambda)$ and unique six-branch extremizer for all $N \ge 6$ and all $\lambda \ge 4/35$.

```{=latex}
\begin{theorem}[Endpoint peak reduction and six-branch signed cascade]\label{thm:cascade}
```

For every integer $N \ge 6$ and every $\lambda \ge 4/35$, the sharp constant $C_N(\lambda)$ in (3) is independent of $N$ ($C_N(\lambda) = C(\lambda)$) and is attained uniquely, up to global sign change and nonzero scalar multiplication, at the free right endpoint $u_N = 1$ by the reverse-indexed profile $v = (1, x, y, z, w, 0, \dots, 0)$ ($v_j = 0$ for all $j \ge 5$) across six exact rational branches:

1. **Branch 1 ($\lambda \in [4, \infty)$, support $\{0\}$):** $x = y = z = w = 0$, with
   $$\frac{1}{C(\lambda)} = \lambda + 1. \tag{4}$$
2. **Branch 2 ($\lambda \in [2/3, 4]$, support $\{0, 1\}$):** $x = (4 - \lambda)/10 > 0$ on $[2/3, 4)$, $y = z = w = 0$, with
   $$\frac{1}{C(\lambda)} = \frac{4 + 28\lambda - \lambda^2}{20}. \tag{5}$$
3. **Branch 3 ($\lambda \in [6/23, 2/3]$, support $\{0, 1, 2\}$):** $x = (8 - 5\lambda)/14 > 0$, $y = (6 - 9\lambda)/28 > 0$ on $[6/23, 2/3)$, $z = w = 0$, with
   $$\frac{1}{C(\lambda)} = \frac{4 + 100\lambda - 19\lambda^2}{56}. \tag{6}$$
4. **Branch 4 ($\lambda \in [7/40, 6/23]$, disconnected negative island $\{0, 1, 2\} \cup \{4\}$ on $[7/40, 6/23)$):**
   $$\begin{aligned} x &= \frac{92 - 63\lambda}{158} > 0, \qquad y = \frac{36 - 59\lambda}{158} > 0, \\ z &= 0, \qquad w = \frac{-6 + 23\lambda}{158} < 0 \quad \text{on } [7/40, 6/23), \end{aligned} \tag{7}$$
   with an exact zero bridge site $v_3 = z = 0$ separating the positive tip block $\{0, 1, 2\}$ from the strictly negative island $v_4 = w < 0$ (and matching Branch 3 with $w = 0$ at $\lambda = 6/23$), and
   $$\frac{1}{C(\lambda)} = \frac{20 + 584\lambda - 145\lambda^2}{316}. \tag{8}$$
5. **Branch 5 ($\lambda \in [2/13, 7/40]$, reconnected signed support $\{0, 1, 2, 3, 4\}$ on $(2/13, 7/40)$):**
   $$\begin{aligned} x &= \frac{16 - 27\lambda}{22} > 0, \qquad y = \frac{52 - 195\lambda}{110} > 0, \\ z &= \frac{14 - 80\lambda}{55} > 0, \qquad w = \frac{2 - 13\lambda}{22} < 0 \quad \text{on } (2/13, 7/40), \end{aligned} \tag{9}$$
   with $z = 0$ at $\lambda = 7/40$ and $w = 0$ at $\lambda = 2/13$, and
   $$\frac{1}{C(\lambda)} = \frac{4 + 520\lambda - 425\lambda^2}{220}. \tag{10}$$
6. **Branch 6 ($\lambda \in [4/35, 2/13]$, restored nonnegative support $\{0, 1, 2, 3\}$):**
   $$x = \frac{4 - 5\lambda}{6} > 0, \quad y = \frac{22 - 65\lambda}{60} > 0, \quad z = \frac{2 - 10\lambda}{15} > 0, \quad w = 0, \tag{11}$$
   where the negative island vanishes cleanly at $\lambda = 2/13$ and $z > 0$ throughout $[4/35, 2/13]$, with
   $$\frac{1}{C(\lambda)} = \frac{4 + 260\lambda - 155\lambda^2}{120}. \tag{12}$$

Moreover, the profile $v(\lambda)$ is continuous in $\lambda$, and $1/C(\lambda)$ is $C^1$ and concave on $[4/35, \infty)$ with $(1/C(\lambda))' = \|v(\lambda)\|_1$ at every $\lambda \ge 4/35$ (strictly concave on $[4/35, 4]$ and affine on $[4, \infty)$), matching smoothly across all five transition thresholds $\lambda \in \{4, 2/3, 6/23, 7/40, 2/13\}$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.cascade
label: PROVED
-->

Table \ref{tab:branches} records the six branches, their signed support topologies, and the exact rational threshold values of $C(\lambda)$ at every transition and at the lower boundary $\lambda = 4/35$.

| Branch | $\lambda$ interval | Active sites | Signed topology (interior) | $1/C(\lambda_{\min})$ | $C(\lambda_{\min})$ |
|:---:|:---|:---:|:---|:---:|:---:|
| 1 | $[4, \infty)$ | $\{0\}$ | Nonnegative spike | $5$ | $1/5$ |
| 2 | $[2/3, 4]$ | $\{0, 1\}$ | Connected positive | $10/9$ | $9/10$ |
| 3 | $[6/23, 2/3]$ | $\{0, 1, 2\}$ | Connected positive | $272/529$ | $529/272$ |
| 4 | $[7/40, 6/23]$ | $\{0, 1, 2\} \cup \{4\}$ | Disconnected island ($w < 0$)$^*$ | $477/1280$ | $1280/477$ |
| 5 | $[2/13, 7/40]$ | $\{0, 1, 2, 3, 4\}$ | Reconnected ($z > 0, w < 0$) | $284/845$ | $845/284$ |
| 6 | $[4/35, 2/13]$ | $\{0, 1, 2, 3\}$ | Nonnegative restored ($w = 0$) | $647/2450$ | $2450/647$ |

: Six exact rational branches of Theorem \ref{thm:cascade} for all $N \ge 6$. The right-hand columns give the exact reciprocal and sharp constant at the lower endpoint $\lambda_{\min}$ of each interval. The marker ($w < 0$)$^*$ on Branch 4 indicates $w < 0$ and $z = 0$ on $[7/40, 6/23)$ (with $w = 0$ at $6/23$), while Branch 5 has $z > 0$ and $w < 0$ on $(2/13, 7/40)$.\label{tab:branches}

Notice that $N = 6$ is the exact sharp length threshold for Theorem \ref{thm:cascade}. When $N = 6$, the clamped sites $u_0 = u_1 = 0$ occupy $v_6$ and $v_5$, leaving all four inner sites $v_1, v_2, v_3, v_4$ free so Branch 4 and Branch 5 occur identically for every $N \ge 6$, whereas for $N \le 5$ the site $v_4$ is clamped to $0$ and the negative island is suppressed. Figure \ref{fig:cascade} plots $C(\lambda)$ across all six branches and shows the relative advantage of the disconnected negative island over the nonnegative-constrained relaxation $u \ge 0$ across $[7/40, 6/23]$ (strictly positive on $[7/40, 6/23)$ and vanishing at $6/23$).

![Six-branch sharp constant and negative-island advantage. Left: sharp constant $C(\lambda)$ on $[4/35, 6]$ across shaded branch bands with exact transition markers. Right: relative advantage $(C(\lambda) - C_+(\lambda))/C_+(\lambda)$ of the signed extremizer over the nonnegative-constrained problem ($u \ge 0$) plotted on $[7/40, 6/23]$ (strictly positive on $[7/40, 6/23)$ and vanishing at $6/23$), attaining $+0.107\%$ at $\lambda = 1/5$ and $+0.127\%$ near $\lambda = 0.190$.\label{fig:cascade}](figures/fig1_signed_cascade.png){width=96%}

<!-- audio-description
Figure 1 displays two side-by-side panels. Panel (a) plots the decreasing sharp constant C(lambda) on a logarithmic lambda scale from 4/35 to 6 across six shaded vertical bands, marking C(4/35) = 2450/647, the disconnected-island band [7/40, 6/23), and C(4) = 1/5. Panel (b) plots the percentage advantage of the signed Branch 4 extremizer over the best nonnegative profile u >= 0 across the plotting window [7/40, 6/23] (strictly positive on [7/40, 6/23) and vanishing at 6/23), peaking near 0.127% around lambda = 0.190 and showing +0.107% at lambda = 1/5.
-->

Theorem \ref{thm:cascade} is proved by combining an endpoint peak reduction (Lemma \ref{lem:endpoint}) with a global Bregman-square and subgradient Karush-Kuhn-Tucker (KKT) optimality theorem.

```{=latex}
\begin{theorem}[Global Bregman-square KKT optimality and uniqueness]\label{thm:bregman}
```

Let $N \ge 6$ and $\lambda \ge 4/35$, let $v = (v_0, v_1, \dots, v_N)$ with $v_0 = 1$ and $v_j = 0$ ($j \ge 5$) be the Branch 1-6 profile of Theorem \ref{thm:cascade}, and define the zero-extended reverse second differences and free-coordinate fourth-order gradient residuals by
$$c_j := \begin{cases} v_j - 2v_{j+1} + v_{j+2}, & 0 \le j \le N - 2, \\ 0, & j < 0 \text{ or } j \ge N - 1, \end{cases} \tag{13}$$
$$g_j := 2(c_j - 2c_{j-1} + c_{j-2}) \qquad (1 \le j \le N - 2). \tag{14}$$
Because $v_j = 0$ for all $j \ge 5$ and $N \ge 6$, $c_j = 0$ identically for all $j \ge 5$ as well. For any perturbation $\eta = (\eta_0, \dots, \eta_N)$ satisfying $\eta_0 = \eta_{N-1} = \eta_N = 0$, the exact algebraic Bregman-square identity holds:
$$E_2^{\mathrm{rev}}(v + \eta) + \lambda \|v + \eta\|_1 - E_2^{\mathrm{rev}}(v) - \lambda \|v\|_1 = E_2^{\mathrm{rev}}(\eta) + \sum_{j=1}^{N-2} \Bigl(g_j \eta_j + \lambda\bigl(|v_j + \eta_j| - |v_j|\bigr)\Bigr), \tag{15}$$
where $E_2^{\mathrm{rev}}(w) := \sum_{j=0}^{N-2} (w_j - 2w_{j+1} + w_{j+2})^2$. Moreover, across all six branches:

1. for every free index $1 \le j \le N - 2$, $g_j + \lambda \,\mathrm{sgn}(v_j) = 0$ whenever $v_j \ne 0$, and $|g_j| \le \lambda$ whenever $v_j = 0$;
2. whenever $N \ge 8$, $g_j = 0$ identically for all free indices $7 \le j \le N - 2$ (and for $N = 6, 7$, all free indices satisfy $j \le 5 < 7$);
3. $E_2^{\mathrm{rev}}(\eta) > 0$ whenever $\eta \ne 0$ and $\eta_{N-1} = \eta_N = 0$, proving global optimality and strict uniqueness of $v$ for every $N \ge 6$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.bregman
label: PROVED
-->

The vanishing of $g_j$ for all $j \ge 7$ explains why the infinite family of clamped problems $N \ge 6$ shares one finite six-site certificate: only $g_1, \dots, g_6$ can ever be nonzero, and at $\lambda = 4/35$ the residual $g_5 = (4 - 20\lambda)/15$ reaches $+\lambda$ cleanly from below, signaling the birth of a second negative island at $j = 5$ for $N \ge 7$ when $\lambda < 4/35$ (Proposition \ref{prop:below_threshold}).

## Comparison with earlier work {#sec.related}

Continuous Gagliardo-Nirenberg interpolation inequalities go back to Sz.-Nagy [Szo41], Gagliardo [Gag59], and Nirenberg [Nir59], with sharp constants and optimal profiles for continuous multidimensional families established via nonlinear diffusion and entropy methods by Del Pino and Dolbeault [DD02]. On discrete lattices, Ilyin, Laptev, and Zelik [ILZ15] established sharp discrete $L^\infty$-$L^2$-$H^1$ and higher-order interpolation bounds on $\mathbb{Z}^d$ and periodic grids via Fourier and spectral methods. In the second-order discrete $L^\infty$-$\ell^1$-$H^1$ setting on $\{0, \dots, N\}$ with $u_0 = 0$, the first-difference maximum principle enforces nonnegativity and produces a connected free-boundary parabola whose support expands monotonically across $\lambda_s = 4/(s(s+1))$.

For fourth-order operators, by contrast, positivity preservation notoriously fails under clamped boundary conditions: Duffin [Duf49] constructed sign-changing biharmonic Green's functions on an infinite strip, Garabedian [Gar51] proved sign change on eccentric ellipses, and Gazzola, Grunau, and Sweers [GGS10] provide a comprehensive modern treatise on sign-changing polyharmonic kernels. Oscillatory and variation-diminishing properties of higher-order spline Green's kernels are classical in Karlin [Kar68] and Schoenberg [Sch73], where cardinal spline interpolants decay exponentially with alternating signs on $\mathbb{Z}$. Once the peak is fixed at $v_0 = 1$, minimizing $E_2(v) + \lambda \|v\|_1$ over the remaining free coordinates is a structured full-column-rank weighted Lasso problem whose regularization path is piecewise affine across active-set transitions (compare Mairal and Yu [MY12] for general Lasso path complexity). Here the exact structure of the fourth-order stencil yields an $N$-independent closed-form six-branch rational cascade with a disconnected negative island and a uniform finite-range Bregman certificate for all $N \ge 6$. A literature search conducted on 2026-12-30 across arXiv, OpenAlex, Crossref, Zenodo, GitHub, Hexagon, and the Lean Zulip archive (through 2026-10-25), together with targeted classical checks, found no prior proof of this discrete fourth-order $L^\infty$-$\ell^1$-$H^2$ cascade.

# Endpoint peak reduction {#sec.reduction}

To reduce general clamped signed sequences $u \in \mathbb{R}^{N+1}$ to profiles attaining $\|u\|_\infty = 1$ at the free tip $k = N$, we cannot take sitewise absolute values $|u_k|$ because $|\Delta^2 |u_k|| \le |\Delta^2 u_k|$ fails when $u$ changes sign. Instead, double clamping $u_0 = u_1 = 0$ allows an exact shift-and-truncation with a global sign flip.

```{=latex}
\begin{lemma}[Endpoint peak reduction]\label{lem:endpoint}
```

Let $N \ge 2$ and $\lambda > 0$. Suppose $u \in \mathbb{R}^{N+1}$ satisfies $u_0 = u_1 = 0$ and $\|u\|_\infty = 1$, and pick any peak index $m \in \{2, \dots, N\}$ with $|u_m| = 1$. Set $s := \mathrm{sgn}(u_m) \in \{-1, +1\}$ and $d := N - m$, and define the shifted-and-truncated profile $\tilde{u} \in \mathbb{R}^{N+1}$ by
$$\tilde{u}_k := \begin{cases} 0, & 0 \le k \le d, \\ s\, u_{k - d}, & d + 1 \le k \le N. \end{cases} \tag{16}$$
Then $\tilde{u}_0 = \tilde{u}_1 = 0$, $\tilde{u}_N = 1$, $\|\tilde{u}\|_\infty = 1$, and
$$E_2(\tilde{u}) + \lambda \|\tilde{u}\|_1 \le E_2(u) + \lambda \|u\|_1, \tag{17}$$
with strict inequality whenever $m < N$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.endpoint
label: PROVED
-->

*Proof.* Since $u_0 = u_1 = 0$ and $|u_m| = 1$, we necessarily have $m \ge 2$, so $d = N - m \le N - 2$. At $k = 0$, $0 \le d$ gives $\tilde{u}_0 = 0$. At $k = 1$, either $1 \le d$ (so $\tilde{u}_1 = 0$) or $d = 0$ (so $m = N$ and $\tilde{u}_1 = s u_1 = 0$). At $k = N$, $N > d$ gives $\tilde{u}_N = s u_m = |u_m| = 1$, and $|\tilde{u}_k| \le |u_{k-d}| \le 1$ for all $k > d$, so $\|\tilde{u}\|_\infty = 1$.

For the $\ell^1$ norm, shifting $r = k - d$ gives
$$\|\tilde{u}\|_1 = \sum_{k=d+1}^N |s u_{k-d}| = \sum_{r=1}^m |u_r| \le \sum_{r=0}^N |u_r| = \|u\|_1,$$
with equality if and only if $u_{m+1} = \dots = u_N = 0$.

For the bending energy $E_2(\tilde{u}) = \sum_{k=1}^{N-1} (\tilde{u}_{k+1} - 2\tilde{u}_k + \tilde{u}_{k-1})^2$, every term with $1 \le k \le d - 1$ involves only indices $\le d$ and vanishes. Crucially, at $k = d$ (when $d \ge 1$), we have $\tilde{u}_{d-1} = \tilde{u}_d = 0$ and $\tilde{u}_{d+1} = s u_1 = 0$ by the second clamping condition $u_1 = 0$, so $(\tilde{u}_{d+1} - 2\tilde{u}_d + \tilde{u}_{d-1})^2 = 0$ as well. For $d + 1 \le k \le N - 1$, setting $r = k - d \in \{1, \dots, m - 1\}$ and noting that $\tilde{u}_d = 0 = s u_0$ when $k = d + 1$, we obtain
$$\tilde{u}_{k+1} - 2\tilde{u}_k + \tilde{u}_{k-1} = s(u_{r+1} - 2u_r + u_{r-1}).$$
Since $s^2 = 1$, it follows that
$$E_2(\tilde{u}) = \sum_{r=1}^{m-1} (u_{r+1} - 2u_r + u_{r-1})^2 = E_2(u) - \sum_{r=m}^{N-1} (u_{r+1} - 2u_r + u_{r-1})^2 \le E_2(u).$$
Finally, suppose $m < N$ and equality held in (17). Because $\lambda > 0$, $\|\tilde{u}\|_1 = \|u\|_1$ forces $u_{m+1} = \dots = u_N = 0$. Then the deleted curvature term at $r = m$ satisfies
$$(u_{m+1} - 2u_m + u_{m-1})^2 = (0 - 2s + u_{m-1})^2 \ge (2 - |u_{m-1}|)^2 \ge (2 - 1)^2 = 1 > 0,$$
contradicting $E_2(\tilde{u}) = E_2(u)$. Hence (17) is strict whenever $m < N$. $\square$

\begin{remark}
Even at $\lambda = 0$, the interior peak $m < N$ remains strictly suboptimal because $1/C_m(0) = \bigl(\sum_{j=1}^{m-1} j^2\bigr)^{-1}$ is strictly decreasing in $m$, though we only require $\lambda \ge 4/35 > 0$ here.
\end{remark}

# Bregman-square identity and KKT verification {#sec.bregman}

## Exact algebraic expansion and subgradient pairing {#sec.bregman_id}

Working in reverse coordinates $w_j = u_{N-j}$ ($0 \le j \le N$), note that $E_2(u) = \sum_{k=1}^{N-1} (u_{k+1} - 2u_k + u_{k-1})^2 = \sum_{j=0}^{N-2} (w_j - 2w_{j+1} + w_{j+2})^2 = E_2^{\mathrm{rev}}(w)$ via the involution $j = N - 1 - k$. Fix $v$ with $v_0 = 1$ and $v_{N-1} = v_N = 0$, and let $w = v + \eta$ satisfy $w_0 = 1$ and $w_{N-1} = w_N = 0$, so that $\eta_0 = \eta_{N-1} = \eta_N = 0$.

*Proof of Theorem \ref{thm:bregman}.* Let $c_j = v_j - 2v_{j+1} + v_{j+2}$ and $d_j = \eta_j - 2\eta_{j+1} + \eta_{j+2}$ for $0 \le j \le N - 2$. Expanding each square yields
$$E_2^{\mathrm{rev}}(v + \eta) - E_2^{\mathrm{rev}}(v) = E_2^{\mathrm{rev}}(\eta) + 2 \sum_{j=0}^{N-2} c_j (\eta_j - 2\eta_{j+1} + \eta_{j+2}).$$
Reindexing the three linear sums and applying the boundary conditions $\eta_0 = \eta_{N-1} = \eta_N = 0$ eliminates all boundary terms at $j = 0$, $j = N - 1$, and $j = N$:
$$\sum_{j=0}^{N-2} 2c_j \eta_j = \sum_{j=1}^{N-2} 2c_j \eta_j, \qquad \sum_{j=0}^{N-2} (-4c_j)\eta_{j+1} = \sum_{j=1}^{N-2} (-4c_{j-1})\eta_j, \qquad \sum_{j=0}^{N-2} 2c_j \eta_{j+2} = \sum_{j=2}^{N-2} 2c_{j-2}\eta_j.$$
Combining these with $c_{-1} = c_{-2} = 0$ gives $\sum_{j=1}^{N-2} g_j \eta_j$, and since $\eta_0 = \eta_{N-1} = \eta_N = 0$ we also have $\|v + \eta\|_1 - \|v\|_1 = \sum_{j=1}^{N-2} (|v_j + \eta_j| - |v_j|)$, proving (15).

For any scalar pair $(g, v)$ satisfying $|g| \le \lambda$ and $g v = -\lambda |v|$ (meaning $g = -\lambda$ when $v > 0$, $g = +\lambda$ when $v < 0$, and $|g| \le \lambda$ when $v = 0$), every perturbation $\eta \in \mathbb{R}$ satisfies
$$\begin{aligned}
g \eta + \lambda(|v + \eta| - |v|) &= \bigl(g(v + \eta) + \lambda |v + \eta|\bigr) - (gv + \lambda |v|) \\
&= g(v + \eta) + \lambda |v + \eta| \ge (\lambda - |g|)|v + \eta| \ge 0.
\end{aligned} \tag{18}$$
Thus if items 1-3 of Theorem \ref{thm:bregman} hold, every summand in (15) is nonnegative and hence
$$E_2^{\mathrm{rev}}(v + \eta) + \lambda \|v + \eta\|_1 \ge E_2^{\mathrm{rev}}(v) + \lambda \|v\|_1 + E_2^{\mathrm{rev}}(\eta). \tag{19}$$
Finally, if $E_2^{\mathrm{rev}}(\eta) = 0$ with $\eta_{N-1} = \eta_N = 0$, then in forward coordinates $\tilde{\eta}_k = \eta_{N-k}$ we have $\tilde{\eta}_0 = \tilde{\eta}_1 = 0$ and $\tilde{\eta}_{k+1} = 2\tilde{\eta}_k - \tilde{\eta}_{k-1}$ for $1 \le k \le N - 1$, so induction gives $\tilde{\eta}_k = 0$ for all $0 \le k \le N$. Hence $E_2^{\mathrm{rev}}(\eta) > 0$ whenever $\eta \ne 0$, proving global optimality and strict uniqueness of $v$. It remains to verify items 1-3 and the closed-form formulas of Theorem \ref{thm:cascade} across all six branches. $\square$

## Explicit six-branch KKT verification and $C^1$ transitions {#sec.branches}

For any profile $v = (1, x, y, z, w, 0, \dots, 0)$ with $N \ge 6$ and $v_j = 0$ for $j \ge 5$, the nonzero second differences $c_j$ in (13) are
$$c_0 = 1 - 2x + y, \quad c_1 = x - 2y + z, \quad c_2 = y - 2z + w, \quad c_3 = z - 2w, \quad c_4 = w, \quad c_j = 0 \; (j \ge 5).$$
Consequently $E_2^{\mathrm{rev}}(v) = c_0^2 + c_1^2 + c_2^2 + c_3^2 + c_4^2$, $\|v\|_1 = 1 + |x| + |y| + |z| + |w|$, and the gradient residuals $g_j$ in (14) satisfy $g_j = 0$ identically for all $j \ge 7$, while $g_1, \dots, g_6$ are the exact linear forms
$$\begin{aligned}
g_1 &= 2(-2 + 5x - 4y + z), & g_2 &= 2(1 - 4x + 6y - 4z + w), \\
g_3 &= 2(x - 4y + 6z - 4w), & g_4 &= 2(y - 4z + 6w), \\
g_5 &= 2(z - 4w), & g_6 &= 2w.
\end{aligned} \tag{20}$$
Notice that the linear operator acting on $(x, y, z, w)$ in $(g_1, g_2, g_3, g_4)$ is the symmetric positive-definite Hessian
$$H = 2 \begin{pmatrix} 5 & -4 & 1 & 0 \\ -4 & 6 & -4 & 1 \\ 1 & -4 & 6 & -4 \\ 0 & 1 & -4 & 6 \end{pmatrix},$$
whose normalized matrix $H/2$ has first diagonal entry $5$ rather than $6$ (so $H_{11} = 10$ rather than $12$) because the tip $v_0 = 1$ is fixed rather than clamped, and whose inverse $H^{-1}$ is entrywise strictly positive. The disconnected negative island arises instead from the signed active-set KKT forcing: fixing $v_0 = 1$ induces a negative gradient $-4$ at $j = 1$ and positive gradient $+2$ at $j = 2$, and on Branch 3 ($v_1, v_2 > 0$ with $g_1 = g_2 = -\lambda$) the fourth-order stencil creates a positive residual $g_4 = 2y = (6 - 9\lambda)/14 > 0$ at distance $4$ that crosses $+\lambda$ at $\lambda = 6/23$ before the continued Branch 3 candidate reaches $g_3 = -\lambda$ at $\lambda = 1/5$ (along the actual signed solution, Branch 4 intervenes at $6/23$ and $g_3 = -\lambda$ occurs at $\lambda = 7/40$). We now verify all six branches of Theorem \ref{thm:cascade} directly from (20):

- **Branch 1 ($\lambda \in [4, \infty)$):** $v = (1, 0, 0, 0, 0)$, so $E_2(v) = 1$, $\|v\|_1 = 1$, and $1/C(\lambda) = \lambda + 1$. All $x, y, z, w$ vanish, with $g_1 = -4$, $g_2 = 2$, and $g_3 = g_4 = g_5 = g_6 = 0$. The KKT condition $|g_j| \le \lambda$ holds iff $\lambda \ge 4$.
- **Branch 2 ($\lambda \in [2/3, 4]$):** $x = (4 - \lambda)/10 \in [0, 1/3]$, $y = z = w = 0$. Then $g_1 = -\lambda$ and the inactive residuals are $g_2 = (4\lambda - 6)/5$, $g_3 = (4 - \lambda)/5$, and $g_4 = g_5 = g_6 = 0$. On $[2/3, 4]$, $g_2 + \lambda = (9\lambda - 6)/5 \ge 0$ (hitting $g_2 = -\lambda$ at $\lambda = 2/3$) and $\lambda - g_2 = (\lambda + 6)/5 > 0$, so $|g_2| \le \lambda$; likewise $0 \le g_3 = (4 - \lambda)/5 \le \lambda$. Summing gives $E_2(v) = \lambda^2/20 + 1/5$, $\|v\|_1 = 7/5 - \lambda/10$, and (5).
- **Branch 3 ($\lambda \in [6/23, 2/3]$):** $x = (8 - 5\lambda)/14 \in [1/3, 11/23]$ and $y = (6 - 9\lambda)/28 \in [0, 3/23]$, with $z = w = 0$. Then $g_1 = g_2 = -\lambda$, while the inactive residuals are $g_3 = (13\lambda - 4)/7$ and $g_4 = (6 - 9\lambda)/14$, with $g_5 = g_6 = 0$. On $[6/23, 2/3]$, $|g_3| \le \lambda$ holds because $-\lambda \le (13\lambda - 4)/7 \le \lambda$ reduces to $\lambda \in [1/5, 2/3]$, while $0 \le g_4 \le \lambda$ reduces to $6 - 9\lambda \le 14\lambda$, i.e., $\lambda \ge 6/23$. At $\lambda = 6/23$, $g_4$ reaches $+\lambda$ **before** $g_3$ reaches $-\lambda$ (since $6/23 \approx 0.26087 > 1/5 = 0.20$), forcing $w$ to turn strictly negative before $z$ activates! Summing gives $E_2(v) = 19\lambda^2/56 + 1/14$, $\|v\|_1 = 25/14 - 19\lambda/28$, and (6).
- **Branch 4 ($\lambda \in [7/40, 6/23]$):** $x = (92 - 63\lambda)/158 > 0$, $y = (36 - 59\lambda)/158 > 0$, $z = 0$, and $w = (-6 + 23\lambda)/158 < 0$ on $[7/40, 6/23)$. Solving $g_1 = g_2 = -\lambda$ and $g_4 = +\lambda$ (since $w < 0$) leaves $g_3 = (81\lambda - 28)/79$, $g_5 = (24 - 92\lambda)/79$, and $g_6 = (23\lambda - 6)/79$. On $[7/40, 6/23]$, $g_3 = -\lambda$ at $\lambda = 7/40$ and $(81\lambda - 28)/79 \in [-\lambda, \lambda]$ iff $\lambda \in [7/40, 14]$. Meanwhile $0 \le g_5 \le \lambda$ holds iff $24 \le 171\lambda$ ($\lambda \ge 8/57 \approx 0.14035 < 7/40$), and $|g_6| \le \lambda$ holds trivially since $|23\lambda - 6| < 79\lambda$ on $[7/40, 6/23]$. Summing with $|w| = -w = (6 - 23\lambda)/158$ gives $E_2(v) = 145\lambda^2/316 + 5/79$, $\|v\|_1 = 146/79 - 145\lambda/158$, and (8).
- **Branch 5 ($\lambda \in [2/13, 7/40]$):** At $\lambda = 7/40$, $g_3$ hits $-\lambda$ and $z$ becomes positive: $x = (16 - 27\lambda)/22 > 0$, $y = (52 - 195\lambda)/110 > 0$, $z = (14 - 80\lambda)/55 > 0$ on $(2/13, 7/40)$, and $w = (2 - 13\lambda)/22 < 0$ on $(2/13, 7/40]$, reaching $w = 0$ at $\lambda = 2/13$. Here $g_1 = g_2 = g_3 = -\lambda$ and $g_4 = +\lambda$, while $g_5 = (100\lambda - 12)/55 \in (-\lambda, \lambda)$ (since $100\lambda - 12 \in [-55\lambda, 55\lambda]$ iff $\lambda \in [12/155, 12/45]$) and $g_6 = (2 - 13\lambda)/11 \in (-\lambda, 0]$ on $[2/13, 7/40]$. Summing gives $E_2(v) = 85\lambda^2/44 + 1/55$, $\|v\|_1 = 26/11 - 85\lambda/22$, and (10).
- **Branch 6 ($\lambda \in [4/35, 2/13]$):** $w = 0$ restores nonnegative support $\{0, 1, 2, 3\}$ with $x = (4 - 5\lambda)/6 > 0$, $y = (22 - 65\lambda)/60 > 0$, $z = (2 - 10\lambda)/15 > 0$. Here $g_1 = g_2 = g_3 = -\lambda$, $g_6 = 0$, $g_4 = (19\lambda - 2)/6 \in [-\lambda, \lambda]$ (valid on $[2/25, 2/13]$, and $[4/35, 2/13] \subset [2/25, 2/13]$), and $g_5 = (4 - 20\lambda)/15$. The condition $g_5 \le \lambda$ reads $4 - 20\lambda \le 15\lambda$, i.e., $\lambda \ge 4/35$. Summing gives $E_2(v) = 31\lambda^2/24 + 1/30$, $\|v\|_1 = 13/6 - 31\lambda/12$, and (12).

*Proof of Theorem \ref{thm:cascade}.* First check $|v_j(\lambda)| < 1$ for every $j \ge 1$ and $\lambda \ge 4/35$: monotonicity of the affine coordinates on each interval shows $\max_{j \ge 1} |v_j(\lambda)| \le \max\{1/3, 11/23, 3239/6320, 7/13, 4/7\} = 4/7 < 1$, so $\|v(\lambda)\|_\infty = v_0(\lambda) = 1$ uniquely. By direct substitution at $\lambda \in \{4, 2/3, 6/23, 7/40, 2/13\}$, both $v(\lambda)$ and $1/C(\lambda)$ match continuously across every transition, and on each open branch $1/C(\lambda) = E_2(v(\lambda)) + \lambda \|v(\lambda)\|_1$ is a quadratic polynomial $a + c\lambda - b\lambda^2$ whose derivative $c - 2b\lambda$ equals $\|v(\lambda)\|_1$, matching across the transitions as well ($C^1$ regularity).

For any nonzero $u \in \mathbb{R}^{N+1}$ with $u_0 = u_1 = 0$, homogeneity allows normalizing $\|u\|_\infty = 1$. Lemma \ref{lem:endpoint} produces $\tilde{u}$ with $\tilde{u}_0 = \tilde{u}_1 = 0$, $\tilde{u}_N = 1$, and $E_2(\tilde{u}) + \lambda \|\tilde{u}\|_1 \le E_2(u) + \lambda \|u\|_1$, strictly unless $u$ already attains its peak at $m = N$. Applying (19) in Theorem \ref{thm:bregman} to $w_j = \tilde{u}_{N-j} = v_j + \eta_j$ gives $E_2(u) + \lambda \|u\|_1 \ge E_2(\tilde{u}) + \lambda \|\tilde{u}\|_1 \ge 1/C(\lambda) + E_2^{\mathrm{rev}}(\eta) \ge 1/C(\lambda)$, establishing (3). If equality holds in (3) with $\|u\|_\infty = 1$, strict inequality in Lemma \ref{lem:endpoint} forces $m = N$ (so after global sign normalization $u_N = 1$, $\tilde{u} = u$), and (19) forces $E_2^{\mathrm{rev}}(\eta) = 0$, whence $\eta = 0$ and $u_k = \pm v_{N-k}(\lambda)$ for all $0 \le k \le N$. $\square$

Figure \ref{fig:profiles} displays the normalized reverse-indexed profiles across all six branches and tracks the birth, disconnection ($z = 0$), and vanishing of the negative island $w = v_4(\lambda)$.

![Reverse-indexed extremizers and negative-island lifecycle. Left: normalized profiles $v_j = u_{N-j}$ ($0 \le j \le 6$) across representative parameters from all six branches, showing $v_3 = 0$ and $v_4 < 0$ at $\lambda = 0.20$. Right: bridge amplitude $z = v_3(\lambda)$ and island amplitude $w = v_4(\lambda)$ on $[4/35, 0.29]$, highlighting the disconnected negative island on $[7/40, 6/23)$ with minimum $w(7/40) = -1/80$.\label{fig:profiles}](figures/fig2_negative_island_profiles.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Panel (a) plots the reverse-indexed amplitudes v_j for j = 0..6 across six representative penalty values, with the orange Branch 4 curve at lambda = 0.20 dipping below zero at j = 4 after touching zero at j = 3. Panel (b) zooms into j = 3 (blue) and j = 4 (orange) for lambda in [4/35, 0.29], showing z = 0 and w < 0 on [7/40, 6/23) with w(7/40) = -1/80.
-->

The two panels together trace the full topological cycle of the signed support across the six branches, showing the onset of the negative lobe past the zero bridge site, its reconnection, and its eventual return to zero. In the next section we quantify the exact gap separating this disconnected negative island from nonnegative-constrained profiles and identify the boundary beyond which the next negative wave nucleates.

# Disconnected island advantage and the $\lambda = 4/35$ boundary {#sec.island}

## Quantitative gap over the nonnegative-constrained problem {#sec.nonneg_gap}

To verify that the disconnected negative island is genuinely forced by the fourth-order physics rather than an artifact of notation, we compare $C(\lambda)$ on $(7/40, 6/23)$ against the sharp constant $C_+(\lambda)$ obtained under the additional constraint $u_k \ge 0$.

```{=latex}
\begin{proposition}[Strict advantage of the negative island]\label{prop:island_advantage}
```

For every $N \ge 6$ and every $\lambda \in (7/40, 6/23)$, let $C_+(\lambda)$ be the sharp constant of (3) restricted to nonnegative sequences $u_k \ge 0$ ($u_0 = u_1 = 0$). Then:

1. On $[1/5, 6/23]$, the unique nonnegative extremizer is the Branch 3 profile $(1, (8 - 5\lambda)/14, (6 - 9\lambda)/28, 0, \dots, 0)$ with $1/C_+(\lambda) = (4 + 100\lambda - 19\lambda^2)/56$.
2. On $(7/40, 1/5]$, the unique nonnegative extremizer is the four-site profile $(1, (4 - 5\lambda)/6, (22 - 65\lambda)/60, (2 - 10\lambda)/15, 0, \dots, 0)$ with $1/C_+(\lambda) = (4 + 260\lambda - 155\lambda^2)/120$.
3. On the entire open island interval $(7/40, 6/23)$, $C(\lambda) > C_+(\lambda)$ strictly. In particular, at $\lambda = 1/5$,
   $$C(1/5) = \frac{316}{131} \approx 2.4122137405 > C_+(1/5) = \frac{200}{83} \approx 2.4096385542, \tag{21}$$
   with relative advantage $(C(1/5) - C_+(1/5))/C_+(1/5) = 7/6550 \approx +0.10687\%$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.island_advantage
label: PROVED
-->

*Proof of Proposition \ref{prop:island_advantage}.* Under the constraint $v_j \ge 0$, KKT optimality in (15) requires $g_j + \lambda = 0$ on $v_j > 0$ and $g_j + \lambda \ge 0$ (with no upper bound $g_j \le \lambda$ needed) on $v_j = 0$. On $[1/5, 6/23]$, Branch 3 has $g_3 + \lambda = 20\lambda/7 - 4/7 \ge 0$ and $g_4 + \lambda = 5\lambda/14 + 3/7 > 0$, certifying global optimality among all $v \ge 0$. On $(7/40, 1/5]$, the Branch 6 formula has $x, y > 0$, $z \ge 0$ (strictly positive on $(7/40, 1/5)$ and $z = 0$ at $\lambda = 1/5$), $g_4 + \lambda = (25\lambda - 2)/6 > 0$, and $g_5 + \lambda = (4 - 5\lambda)/15 > 0$, certifying optimality among $v \ge 0$. Comparing $1/C(\lambda)$ in (8) against $1/C_+(\lambda)$ gives
$$\frac{1}{C_+(\lambda)} - \frac{1}{C(\lambda)} = \begin{cases} \dfrac{(23\lambda - 6)^2}{4424}, & \lambda \in [1/5, 6/23), \\[8pt] \dfrac{-7895\lambda^2 + 3020\lambda - 284}{9480}, & \lambda \in (7/40, 1/5]. \end{cases}$$
On $[1/5, 6/23)$, $(23\lambda - 6)^2/4424 > 0$ immediately. On $[7/40, 1/5]$, the gap $(-7895\lambda^2 + 3020\lambda - 284)/9480$ is strictly concave and positive at both endpoints ($11/38400 > 0$ at $7/40$ and $7/15800 > 0$ at $1/5$), so $1/C_+(\lambda) > 1/C(\lambda)$ and hence $C(\lambda) > C_+(\lambda)$ on all of $(7/40, 6/23)$. $\square$

## Small chains ($N \le 5$) and the $\lambda = 4/35$ boundary {#sec.boundary}

Let us briefly document the clamping boundary $N < 6$ and what happens immediately below $\lambda = 4/35$, so the scope of Theorem \ref{thm:cascade} is completely transparent.

```{=latex}
\begin{proposition}[Clamping at $N \le 5$ and post-$4/35$ wave nucleation]\label{prop:below_threshold}
```

1. **Small chains ($2 \le N \le 5$).** Because $u_0 = u_1 = 0$ clamps $v_{N-1} = v_N = 0$, only $1 \le j \le N - 2$ are free coordinates in (15) and the negative island at $j = 4$ cannot activate when $N \le 5$: for $N = 2$, $C_2(\lambda) = 1/(1 + \lambda)$ for all $\lambda \ge 0$; for $N = 3$, Branch 2 extends down to $\lambda = 0$; for $N = 4$, Branch 3 extends down to $\lambda = 0$; and for $N = 5$, Branch 3 meets the nonnegative four-site Branch 6 formula at $\lambda = 1/5$, which holds down to $\lambda = 0$.
2. **Threshold $\lambda = 4/35$ for $N = 6$ versus $N \ge 7$.** At $N = 6$, the site $j = 5$ is clamped ($v_5 = u_1 = 0$), so Branch 6 remains optimal below $4/35$ down to $\lambda = 2/25$, where $g_4 = (19\lambda - 2)/6$ reaches $-\lambda$ and $v_4 = (2 - 25\lambda)/22$ turns positive on $[0, 2/25)$. For every $N \ge 7$, $j = 5$ is a free site, and on $[16/223, 4/35]$ the unique extremizer is Branch 7 with $v_4 = 0$,
   $$\begin{aligned}
   v_1 &= \frac{56 - 75\lambda}{83}, & v_2 &= \frac{126 - 397\lambda}{332}, & v_3 &= \frac{24 - 127\lambda}{166}, \\
   v_4 &= 0, & v_5 &= \frac{-4 + 35\lambda}{166} < 0 \quad \text{on } [16/223, 4/35),
   \end{aligned} \tag{22}$$
   and sharp reciprocal constant $1/C_N(\lambda) = (20 + 1476\lambda - 1021\lambda^2)/664$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.below_threshold
label: PROVED
-->

*Proof of Proposition \ref{prop:below_threshold}.* By Lemma \ref{lem:endpoint} (valid for all $N \ge 2$ and $\lambda > 0$, with the $\lambda = 0$ remark covering $\lambda = 0$), every extremizer concentrates at $v_0 = 1$, and by the algebraic Bregman-square identity (15) and scalar subgradient pairing (18) (whose derivations in Section \ref{sec.bregman_id} hold for any fixed-tip profile $v$ with $v_0 = 1$ and $v_{N-1} = v_N = 0$, independently of $\lambda \ge 4/35$), satisfying the free-coordinate KKT conditions on $1 \le j \le N - 2$ together with $\|v\|_\infty = 1$ and $E_2^{\mathrm{rev}}(\eta) > 0$ proves global optimality and strict uniqueness up to global sign and nonzero scaling.

For $N = 2$, $N - 2 = 0$ leaves no free coordinates, so $v = (1, 0, 0)$ for all $\lambda \ge 0$. For $N = 3$, only $j = 1$ is free ($v_2 = v_3 = 0$), so Branch 1 ($g_1 = -4$) switches at $\lambda = 4$ to Branch 2 ($g_1 = -\lambda$, $x = (4 - \lambda)/10 > 0$ on $[0, 4)$ and $x = 0$ at $\lambda = 4$, with $|x| \le 2/5 < 1$) on $[0, 4]$. For $N = 4$, only $j \in \{1, 2\}$ are free ($v_3 = v_4 = 0$), so Branch 2 holds on $[2/3, 4]$ and Branch 3 ($g_1 = g_2 = -\lambda$, $x = (8 - 5\lambda)/14 > 0$, $y = (6 - 9\lambda)/28 > 0$ on $[0, 2/3)$ and $y = 0$ at $\lambda = 2/3$, with $|x| \le 4/7 < 1$ and $|y| \le 3/14 < 1$) holds on $[0, 2/3]$. For $N = 5$, the free indices are $\{1, 2, 3\}$ ($v_4 = v_5 = 0$); in Branch 3 the sole remaining free inactive condition is $-\lambda \le g_3 = (13\lambda - 4)/7 \le \lambda$, which holds on $[1/5, 2/3]$ and saturates $g_3 = -\lambda$ at $\lambda = 1/5$, transitioning continuously ($z = 0$ at $1/5$) to the Branch 6 formula (11) with $v_4 = 0$, $g_1 = g_2 = g_3 = -\lambda$, $x \in [1/2, 2/3]$, $y \in [3/20, 11/30]$, and $z \in [0, 2/15]$ (all bounded in modulus by $2/3 < 1$), valid on all of $[0, 1/5]$.

For $N = 6$, the free indices are $\{1, 2, 3, 4\}$ ($v_5 = v_6 = 0$), so $g_5$ is not a free residual and Branch 6 remains KKT-optimal below $4/35$ until $g_4 = (19\lambda - 2)/6 = -\lambda$ at $\lambda = 2/25$. Solving $g_1 = g_2 = g_3 = g_4 = -\lambda$ with $v_5 = v_6 = 0$ yields $v_1 = (16 - 35\lambda)/22 \in (6/11, 8/11]$, $v_2 = (52 - 265\lambda)/110 \in (3/11, 26/55]$, $v_3 = (14 - 120\lambda)/55 \in (2/25, 14/55]$, and $v_4 = (2 - 25\lambda)/22 \in (0, 1/11]$ on $[0, 2/25)$ (so $\|v\|_\infty = 1$, with reciprocal cost $(4 + 560\lambda - 805\lambda^2)/220$), certifying uniqueness for $N = 6$ down to $\lambda = 0$.

Finally, for $N \ge 7$, $j = 5$ is free and $g_5 = (4 - 20\lambda)/15$ saturates $+\lambda$ at $\lambda = 4/35$. Writing $r := v_5$ and setting $v_4 = 0$ and $v_j = 0$ ($j \ge 6$), the general second differences (13) are
$$c_0 = 1 - 2x + y, \quad c_1 = x - 2y + z, \quad c_2 = y - 2z, \quad c_3 = z + r, \quad c_4 = -2r, \quad c_5 = r,$$
with $c_j = 0$ for $j \ge 6$. Hence (14) yields $g_1 = 2(-2 + 5x - 4y + z)$, $g_2 = 2(1 - 4x + 6y - 4z)$, $g_3 = 2(x - 4y + 6z + r)$, $g_4 = 2(y - 4z - 4r)$, $g_5 = 2(z + 6r)$, $g_6 = -8r$, $g_7 = 2r$, and $g_j = 0$ for $j \ge 8$ (when $N \ge 9$). Solving $g_1 = g_2 = g_3 = -\lambda$ and $g_5 = +\lambda$ gives (22), on $[16/223, 4/35]$ satisfying $0 < v_1 < 56/83 < 1$, $0 < v_2 < 126/332 < 1$, $0 < v_3 < 24/166 < 1$, and $|v_5| \le 4/166 < 1$ (so $\|v\|_\infty = 1$, with $v_5 < 0$ on $[16/223, 4/35)$ and $v_5 = 0$ at $4/35$), and $E_2^{\mathrm{rev}}(v) + \lambda \|v\|_1 = (20 + 1476\lambda - 1021\lambda^2)/664$. Substituting (22) gives $g_4 = (339\lambda - 34)/166$, $g_6 = (16 - 140\lambda)/83$, and $g_7 = (35\lambda - 4)/83$. On $[16/223, 4/35]$, $|g_4| \le \lambda$ holds on $[34/505, 34/173] \supset [16/223, 4/35]$, $|g_6| \le \lambda$ holds on $[16/223, 16/57]$ (saturating $g_6 = +\lambda$ at $\lambda = 16/223$), and $|g_7| \le \lambda$ holds on $[2/59, 4/35]$ (with $g_7 = 0$ at $4/35$). By (15) and (18), Branch 7 is globally optimal and strictly unique on $[16/223, 4/35]$ for every $N \ge 7$. $\square$

Figure \ref{fig:kkt} shows the normalized KKT residual band $g_j(\lambda)/\lambda \in [-1, +1]$ across $\lambda \ge 4/35$ and illustrates the $g_5/\lambda = +1$ crossing at $\lambda = 4/35$, alongside the contrast between the fourth-order sign-changing waves and the nonnegative second-order $H^1$ extremizer.

![KKT residual band and fourth-order versus second-order sign behavior. Left: normalized gradient ratios $g_j(\lambda)/\lambda$ ($j = 2, \dots, 6$) remain inside the KKT admissibility band $[-1, +1]$ for all $\lambda \ge 4/35$, with $g_5/\lambda$ reaching $+1$ at $\lambda = 4/35$. Right: minimum amplitude $\min_j v_j(\lambda)$ showing the Branch 4-5 negative island ($-1/80$ at $7/40$) and Branch 7 nucleation ($N \ge 7$, $\lambda < 4/35$) in contrast to the nonnegative second-order $H^1$ extremizer.\label{fig:kkt}](figures/fig3_kkt_bregman_residuals.png){width=96%}

<!-- audio-description
Figure 3 shows two panels. Panel (a) plots the normalized KKT residuals g_j(lambda)/lambda for j = 2..6 against lambda in [4/35, 0.34], all remaining inside the gray [-1, +1] strip, with g_5/lambda hitting +1 at lambda = 4/35. Panel (b) compares the minimum profile entry min_j v_j(lambda) for the fourth-order bending energy (orange, dipping to -1/80 at 7/40 and turning negative again below 4/35 for N >= 7) against the flat zero baseline of the second-order H^1 extremizer (blue dashed).
-->

# Formal verification and numerical certificates {#sec.verification}

Lean 4 formally verifies the sharp inequality, witness attainment, non-strict endpoint reduction, supporting energy identities, and open-interval island sign separation across `lean/FourthOrderCascade/`, while strict endpoint loss, extremizer uniqueness, regularity, Proposition \ref{prop:island_advantage}, and Proposition \ref{prop:below_threshold} are proved analytically and checked on finite instances via exact rational C99 and Python routines.

The Lean 4 project (`lean/`, Mathlib `v4.36.0`) defines `bendingEnergy`, `l1Norm`, `linfNorm`, `revEnergy`, `revDiff2`, `revGrad`, `branchProfile`, `invCFourth`, and `witnessForward`, and exposes seven theorems in `lean/Challenge.lean` (a compact statement-only audit file with `sorry` placeholders whose definitions and theorem types are compiler-checked via `lean-challenge-check` against the `sorry`-free proof modules `Defs.lean`, `Bregman.lean`, and `Cascade.lean`):

- `subgradient_nonneg` (scalar KKT subgradient inequality (18));
- `bending_bregman_identity` (exact quadratic Bregman-square expansion (15));
- `bending_energy_pos_of_nonzero` (strict positivity $E_2(\eta) > 0$ for nonzero clamped perturbations);
- `endpoint_shift_reduction` (non-strict shift-and-truncation reduction of Lemma \ref{lem:endpoint});
- `six_branch_exact_kkt` (Theorem \ref{thm:cascade} universal sharp inequality for all $N \ge 6$, $\lambda \ge 4/35$, and arbitrary signed $u$);
- `six_branch_attains` (exact equality attainment by `witnessForward`);
- `negative_island_strict` (strict sign separation $v_1 > 0, v_2 > 0, v_3 = 0, v_4 < 0$ on $(7/40, 6/23)$).

Every proof declaration in `FourthOrderCascade` compiles with zero `sorry`, passes `lake env leanchecker` across all three proof modules (`Defs`, `Bregman`, `Cascade`), passes `lean-challenge-check`, and uses strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The strict $m < N$ loss clause of Lemma \ref{lem:endpoint}, extremizer uniqueness $u_k = \pm v_{N-k}(\lambda)$, $C^1$ regularity of $1/C(\lambda)$, Proposition \ref{prop:island_advantage}, and Proposition \ref{prop:below_threshold} are proved analytically in the text and checked computationally rather than formalized in Lean 4. Table \ref{tab:checks} summarizes the formal and computational verification suite archived in `code/` and `results/`.

| Verification suite | Coverage | Precision / method | Outcome |
|:---|:---|:---|:---:|
| Lean 4 kernel | Theorem 1 ineq/att, Theorem 2 id, island | Mathlib `v4.36.0` + `leanchecker` | 7/7 theorems |
| C99 KKT & Bregman | Sampled $N \le 20$, 114 states | Exact 128-bit rational | 114/114 pass |
| C99 transitions & endpoints | 5 switches, 6 endpoints | Exact $\mathbb{Q}$ (`FMA=0`) | 11/11 pass$^*$ |
| C99 `--selftest` | 4 deliberate mutations | `-O0 == -O2 == UBSan+ASan` | 4/4 rejected |
| Python `verify.py` | Sampled $N \le 20$, 6 endpoints | Exact $\mathbb{Q}$ + 50-digit check | 4/4 suites |
| Adversarial signed sweep | 12,000 random signed vectors | Exact $\mathbb{Q}$ (`Fraction`) | 0 violations |

: Summary of formal Lean 4 (`lean/`), zero-`libm` C99 (`code/certify_fourth_order_cascade.c`), and exact Python (`code/verify.py`) verification suites; the main KKT sweeps sample $N \in \{6, 7, 8, 10, 15, 20\}$ (and `verify.py` also checks $N \in \{2..6\}$ small chains, $N \in \{7, 10, 12\}$ for Branch 7, and $N \in \{6, 7, 10, 14\}$ in the adversarial sweep). The entry 11/11 pass$^*$ verifies all 5 $C^1$ branch transitions and all 6 endpoint constants ($1/5$, $9/10$, $529/272$, $1280/477$, $845/284$, $2450/647$) identically across GCC 15.2.0 and GCC 13.3.0 with `FMA=0`, with `--selftest` verified across `-O0`, `-O2`, and UBSan+ASan.\label{tab:checks}

The numerical checks verify finite-range instances and are not invoked by any proof in the paper.

# Concluding remarks {#sec.concluding}

We have established the exact sharp constant and unique extremizer for the discrete fourth-order cantilever interpolation inequality $\|u\|_\infty^2 \le C_N(\lambda)(E_2(u) + \lambda \|u\|_1 \|u\|_\infty)$ across all $N \ge 6$ and all $\lambda \ge 4/35$. Unlike the second-order $H^1$ cascade, fourth-order bending curvature breaks sign preservation and drives a six-branch $N$-independent cascade in which a disconnected negative island $\{0, 1, 2\} \cup \{4\}$ emerges on $[7/40, 6/23)$, reconnects on $(2/13, 7/40)$, and vanishes at $2/13$. Global optimality and strict uniqueness follow for every $N \ge 6$ from an exact finite-rank Bregman-square subgradient identity whose free residuals vanish identically past site six.

## Scope {#sec.scope}

The main theorems govern finite one-dimensional chains $\{0, \dots, N\}$ of length $N \ge 6$ with cantilever clamping $u_0 = u_1 = 0$ and a free right endpoint, for penalty parameters $\lambda \ge 4/35$. Small chains ($N \le 5$) and the nucleation of the next negative wave on $[16/223, 4/35)$ ($N \ge 7$) are proved in Proposition \ref{prop:below_threshold}; the complete classification on $0 < \lambda < 4/35$, periodic or two-sided clamped chains, and higher-order difference operators lie outside the scope of this work.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/` (including `lean/Challenge.lean`), the zero-`libm` C99 certifier and Python verification/figure scripts in `code/`, archived logs in `results/`, rendered figures in `figures/`, and a plain-language companion introduction in `intro/`. Verification commands:

```text
python3 code/verify.py
python3 code/make_figures.py
bash code/run_c99.sh
cd lean && lake build && lake env lean AxiomsCheck.lean
```

The C99 certifier was verified byte-identical across `-O0`, `-O2`, and `-fsanitize=undefined,address` on GCC 15.2.0 and GCC 13.3.0 with `FMA=0`. The code and data are archived at https://github.com/mik-tf/discrete-fourth-order-signed-support-cascade (DOI: 10.5281/zenodo.25837438).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Filippo Gazzola, Hans-Christoph Grunau, and Guido Sweers, whose analysis of sign-changing clamped biharmonic Green's functions in *Polyharmonic Boundary Value Problems* [GGS10], together with the spline energy theory of Isaac Schoenberg [Sch73], the variation-diminishing framework of Samuel Karlin [Kar68], and the discrete interpolation bounds of Alexei Ilyin, Ari Laptev, and Sergey Zelik [ILZ15], led us to investigate sign-changing support cascades for fourth-order discrete bending energies.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[DD02]** M. Del Pino, J. Dolbeault, *Best constants for Gagliardo-Nirenberg inequalities and applications to nonlinear diffusions*, J. Math. Pures Appl. **81** (2002), no. 9, 847-875, doi:10.1016/S0021-7824(02)01266-7.
- **[Duf49]** R. J. Duffin, *On a question of Hadamard concerning super-biharmonic functions*, J. Math. Phys. **27** (1949), 253-258.
- **[Gag59]** E. Gagliardo, *Ulteriori proprietà di alcune classi di funzioni in più variabili*, Ricerche Mat. **8** (1959), 24-51.
- **[Gar51]** P. R. Garabedian, *A partial differential equation arising in conformal mapping*, Pacific J. Math. **1** (1951), 485-524.
- **[GGS10]** F. Gazzola, H.-Ch. Grunau, G. Sweers, *Polyharmonic Boundary Value Problems: Positivity Preserving and Nonlinear Higher Order Elliptic Equations in Bounded Domains*, Lecture Notes in Mathematics, vol. 1991, Springer, Berlin, 2010, doi:10.1007/978-3-642-12245-3.
- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Kar68]** S. Karlin, *Total Positivity, Volume I*, Stanford University Press, Stanford, CA, 1968.
- **[MY12]** J. Mairal, B. Yu, *Complexity analysis of the Lasso regularization path*, Proceedings of the 29th International Conference on Machine Learning (ICML), 2012, arXiv:1205.0079.
- **[Nir59]** L. Nirenberg, *On elliptic partial differential equations*, Ann. Sc. Norm. Super. Pisa (3) **13** (1959), no. 2, 115-162.
- **[Sch73]** I. J. Schoenberg, *Cardinal Spline Interpolation*, CBMS-NSF Regional Conference Series in Applied Mathematics, no. 12, SIAM, Philadelphia, PA, 1973, doi:10.1137/1.9781611970555.
- **[Szo41]** B. Sz.-Nagy, *Über Integralungleichungen zwischen einer Funktion und ihrer Ableitung*, Acta Sci. Math. (Szeged) **10** (1941), 64-74.
