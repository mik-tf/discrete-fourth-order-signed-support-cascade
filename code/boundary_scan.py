#!/usr/bin/env python3
"""Adversarial boundary-hypothesis scan (MT-425) for the fourth-order signed support cascade."""
from fractions import Fraction


def main():
    print("# Adversarial Boundary-Hypothesis Scan (MT-425)")
    print("Hypothesis boundaries tested for Theorem 1, Theorem 2, Lemma 3, Proposition 4, Proposition 5:")

    # 1. Relaxing u_1 = 0 (keeping only u_0 = 0): linear ramp u_k = k/N gives E_2(u) = 0
    for N in [6, 8, 12]:
        u_ramp = [Fraction(k, N) for k in range(N + 1)]
        e2_ramp = sum((u_ramp[k + 1] - 2 * u_ramp[k] + u_ramp[k - 1]) ** 2 for k in range(1, N))
        l1_ramp = sum(abs(x) for x in u_ramp)
        assert e2_ramp == 0
        print(f"  [Clamping boundary u_1=0] N={N}: ramp u_k=k/N has E2=0, ||u||_1={l1_ramp}, violates E2>0")

    # 2. Small-chain boundary N < 6 (N = 5) at lam = 1/5 (Branch 4 interior)
    lam = Fraction(1, 5)
    inv_c_b3 = -(19 * lam ** 2 - 100 * lam - 4) / 56
    inv_c_b4 = -(145 * lam ** 2 - 584 * lam - 20) / 316
    assert inv_c_b3 > inv_c_b4
    print(f"  [Length boundary N>=6] At lam=1/5: N=5 clamped to 1/C={inv_c_b3} (C={1/inv_c_b3}) vs N>=6 1/C={inv_c_b4} (C={1/inv_c_b4}) => N>=6 is sharp")

    # 3. Penalty boundary lam >= 4/35: N=6 vs N>=7 split at lam = 1/10
    lam_below = Fraction(1, 10)
    inv_c_b6_below = -(155 * lam_below ** 2 - 260 * lam_below - 4) / 120
    x7 = (56 - 75 * lam_below) / 83
    y7 = (126 - 397 * lam_below) / 332
    z7 = (24 - 127 * lam_below) / 166
    r7 = (35 * lam_below - 4) / 166
    v7 = [Fraction(1), x7, y7, z7, Fraction(0), r7, Fraction(0), Fraction(0)]
    e2_7 = sum((v7[j] - 2 * v7[j + 1] + v7[j + 2]) ** 2 for j in range(6))
    l1_7 = sum(abs(a) for a in v7)
    inv_c_b7_below = e2_7 + lam_below * l1_7
    assert inv_c_b7_below < inv_c_b6_below
    print(f"  [Parameter boundary lam>=4/35] At lam=1/10: N=6 gives 1/C={inv_c_b6_below} vs N>=7 B7 gives 1/C={inv_c_b7_below} (v5={r7}<0) => 4/35 is sharp")

    # 4. Nonnegativity boundary: signed island strictly beats u >= 0 across (7/40, 6/23)
    samples = [Fraction(7, 40) + Fraction(k, 400) for k in range(1, 34) if Fraction(7, 40) + Fraction(k, 400) < Fraction(6, 23)]
    for p in samples:
        i4 = -(145 * p ** 2 - 584 * p - 20) / 316
        inn = -(19 * p ** 2 - 100 * p - 4) / 56 if p >= Fraction(1, 5) else -(155 * p ** 2 - 260 * p - 4) / 120
        assert i4 < inn
    print(f"  [Sign boundary u>=0 vs signed] {len(samples)} sample points across (7/40, 6/23): 1/C_signed < 1/C_nonneg strictly on all {len(samples)}/{len(samples)} points")
    print("STATUS: PASS")


if __name__ == "__main__":
    main()
