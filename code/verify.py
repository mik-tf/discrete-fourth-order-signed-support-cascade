#!/usr/bin/env python3
"""Independent exact Fraction and 50-digit mpmath verification suite for:
Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade (lambda >= 4/35, N >= 6).

Pure Python / NumPy / SymPy / mpmath (zero scipy).
"""
from fractions import Fraction
import random
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def bending_energy_exact(u):
    return sum((u[k + 1] - 2 * u[k] + u[k - 1]) ** 2 for k in range(1, len(u) - 1))


def l1_exact(u):
    return sum(abs(x) for x in u)


def linf_exact(u):
    return max(abs(x) for x in u)


def branch_info(lam: Fraction):
    if lam >= Fraction(4, 1):
        v5 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        invC = lam + 1
        return 1, v5, invC
    if lam >= Fraction(2, 3):
        v5 = (Fraction(1), (4 - lam) / 10, Fraction(0), Fraction(0), Fraction(0))
        invC = -(lam ** 2 - 28 * lam - 4) / 20
        return 2, v5, invC
    if lam >= Fraction(6, 23):
        v5 = (Fraction(1), (8 - 5 * lam) / 14, (6 - 9 * lam) / 28, Fraction(0), Fraction(0))
        invC = -(19 * lam ** 2 - 100 * lam - 4) / 56
        return 3, v5, invC
    if lam >= Fraction(7, 40):
        v5 = (
            Fraction(1),
            (92 - 63 * lam) / 158,
            (36 - 59 * lam) / 158,
            Fraction(0),
            (-6 + 23 * lam) / 158,
        )
        invC = -(145 * lam ** 2 - 584 * lam - 20) / 316
        return 4, v5, invC
    if lam >= Fraction(2, 13):
        v5 = (
            Fraction(1),
            (16 - 27 * lam) / 22,
            (52 - 195 * lam) / 110,
            (14 - 80 * lam) / 55,
            (2 - 13 * lam) / 22,
        )
        invC = -(425 * lam ** 2 - 520 * lam - 4) / 220
        return 5, v5, invC
    v5 = (
        Fraction(1),
        (4 - 5 * lam) / 6,
        (22 - 65 * lam) / 60,
        (2 - 10 * lam) / 15,
        Fraction(0),
    )
    invC = -(155 * lam ** 2 - 260 * lam - 4) / 120
    return 6, v5, invC


def verify_kkt_and_bregman():
    test_lams = [
        Fraction(4, 35), Fraction(1, 8), Fraction(1, 7), Fraction(2, 13),
        Fraction(1, 6), Fraction(7, 40), Fraction(19, 100), Fraction(1, 5),
        Fraction(1, 4), Fraction(6, 23), Fraction(1, 3), Fraction(1, 2),
        Fraction(2, 3), Fraction(1, 1), Fraction(2, 1), Fraction(4, 1),
        Fraction(5, 1), Fraction(10, 1),
    ]
    checked = 0
    for N in [6, 7, 8, 10, 15, 20]:
        for lam in test_lams:
            b, v5, invC = branch_info(lam)
            v = list(v5) + [Fraction(0)] * (N + 1 - 5)
            u = list(reversed(v))
            assert u[0] == 0 and u[1] == 0 and u[N] == 1
            assert all(abs(val) <= 1 for val in v)
            E2 = bending_energy_exact(u)
            L1 = l1_exact(u)
            assert E2 + lam * L1 == invC, f"invC mismatch at N={N}, lam={lam}"

            # Reverse second differences and gradient
            c = [v[j] - 2 * v[j + 1] + v[j + 2] for j in range(N - 1)]
            for j in range(1, N - 1):
                g = 2 * (c[j] - 2 * c[j - 1] + (c[j - 2] if j >= 2 else Fraction(0)))
                if v[j] > 0:
                    assert g + lam == 0
                elif v[j] < 0:
                    assert g - lam == 0
                else:
                    assert abs(g) <= lam
                if j >= 7:
                    assert g == 0
            checked += 1
    print(f"[1] Exact Fraction KKT & N-independence at sampled N in {{6, 7, 8, 10, 15, 20}}: {checked}/{checked} PASS")


def verify_adversarial_signed_vectors():
    rng = random.Random(20261230)
    test_lams = [
        Fraction(4, 35), Fraction(1, 7), Fraction(2, 13), Fraction(1, 6),
        Fraction(7, 40), Fraction(1, 5), Fraction(1, 4), Fraction(6, 23),
        Fraction(1, 2), Fraction(2, 3), Fraction(2, 1), Fraction(5, 1),
    ]
    trials = 0
    for lam in test_lams:
        _, v5, invC = branch_info(lam)
        for N in [6, 7, 10, 14]:
            # Generate 250 random signed vectors (interior peaks, sign flips, near-extremals)
            v_opt = list(v5) + [Fraction(0)] * (N + 1 - 5)
            u_opt = list(reversed(v_opt))
            for t in range(250):
                if t < 80:
                    # Near-extremal signed perturbation
                    u = [Fraction(0), Fraction(0)] + [
                        u_opt[k] + Fraction(rng.randint(-40, 40), 100) for k in range(2, N + 1)
                    ]
                elif t < 160:
                    # Interior peak with oscillating tail
                    m = rng.randint(2, N)
                    u = [Fraction(0), Fraction(0)] + [
                        Fraction(rng.randint(-100, 100), 100) for _ in range(2, N + 1)
                    ]
                    u[m] = Fraction(1) if rng.randint(0, 1) == 0 else Fraction(-1)
                else:
                    # Fully random signed vector
                    u = [Fraction(0), Fraction(0)] + [
                        Fraction(rng.randint(-200, 200), 50) for _ in range(2, N + 1)
                    ]
                H = linf_exact(u)
                if H == 0:
                    continue
                lhs = (H ** 2) * invC
                rhs = bending_energy_exact(u) + lam * H * l1_exact(u)
                assert lhs <= rhs, f"Violation at N={N}, lam={lam}: {lhs} > {rhs}"
                trials += 1
    print(f"[2] Adversarial exact-Fraction signed vector sweep: {trials} vectors, 0 violations PASS")


def verify_nonneg_vs_signed_island():
    """On (7/40, 6/23), solve the nonnegative-constrained problem u >= 0 exactly via active-set KKT
    and show the disconnected negative island strictly beats every nonnegative profile.
    """
    # For u >= 0 on (7/40, 6/23): g_4 in B3 is 3/7 - 9*lam/14 > 0? Wait: check B3 g_3!
    # In B3: g_3 = (13*lam - 4)/7. On (7/40, 6/23), 13*lam - 4 < 13*6/23 - 4 = -14/23 < 0!
    # And g_3 < -lam <=> (13*lam - 4)/7 < -lam <=> 20*lam < 4 <=> lam < 1/5!
    # While g_4 = (6 - 9*lam)/14 > 0 on (7/40, 6/23) -> under u >= 0, g_4 >= -lam ALWAYS holds!
    # Wait: at lam in (1/5, 6/23), in B3 we have g_4 > lam (which forces w < 0 for signed u),
    # whereas under u >= 0, w >= 0 is blocked, so B3 STILL satisfies u >= 0 KKT:
    # g_j + lam >= 0 for ALL j with equality on v_j > 0!
    # At lam in (7/40, 1/5), g_3 < -lam so z > 0 activates (B6-like nonnegative 4-site profile),
    # still strictly worse than the negative-island B4 profile!
    for lam in [Fraction(9, 50), Fraction(1, 5), Fraction(6, 25)]:
        _, v5_signed, invC_signed = branch_info(lam)
        if lam >= Fraction(1, 5):
            # Best nonnegative profile is B3: (1, (8-5*lam)/14, (6-9*lam)/28, 0, 0)
            v5_nn = (Fraction(1), (8 - 5 * lam) / 14, (6 - 9 * lam) / 28, Fraction(0), Fraction(0))
            invC_nn = -(19 * lam ** 2 - 100 * lam - 4) / 56
        else:
            # Best nonnegative profile is 4-site nonnegative B6 formula!
            v5_nn = (Fraction(1), (4 - 5 * lam) / 6, (22 - 65 * lam) / 60, (2 - 10 * lam) / 15, Fraction(0))
            invC_nn = -(155 * lam ** 2 - 260 * lam - 4) / 120
        # Verify nonnegative KKT: g_j + lam >= 0 everywhere and = 0 on v_j > 0
        v = list(v5_nn) + [Fraction(0)] * 5
        c = [v[j] - 2 * v[j + 1] + v[j + 2] for j in range(8)]
        for j in range(1, 8):
            g = 2 * (c[j] - 2 * c[j - 1] + (c[j - 2] if j >= 2 else Fraction(0)))
            assert v[j] >= 0
            if v[j] > 0:
                assert g + lam == 0
            else:
                assert g + lam >= 0
        C_signed = 1 / invC_signed
        C_nn = 1 / invC_nn
        assert C_signed > C_nn
        gap_pct = float((C_signed - C_nn) / C_nn * 100)
        print(
            f"  lam={str(lam):5s}: C_signed={float(C_signed):.10f} ({C_signed}) > "
            f"C_nonneg={float(C_nn):.10f} ({C_nn}), island gain={gap_pct:.6f}%",
        )
    print("[3] Signed island strictly beats nonnegative relaxation on (7/40, 6/23): PASS")


def verify_small_N_and_below_4_35():
    # Confirm N=2..5 small-chain exact behavior across all branches down to lam=0
    # N=2: only {0}, 1/C(lam) = lam + 1 for all lam >= 0
    for lam in [Fraction(0), Fraction(1, 5), Fraction(5)]:
        v2 = [Fraction(1), Fraction(0), Fraction(0)]
        assert bending_energy_exact(list(reversed(v2))) + lam * l1_exact(v2) == lam + 1
    # N=3: {0,1} for lam < 4, {0} for lam >= 4 (j=2 is clamped)
    for lam in [Fraction(0), Fraction(1, 4), Fraction(2, 3), Fraction(3)]:
        v3 = [Fraction(1), (4 - lam) / 10, Fraction(0), Fraction(0)]
        c3 = [v3[j] - 2 * v3[j + 1] + v3[j + 2] for j in range(2)]
        g1 = 2 * (c3[1] - 2 * c3[0])
        assert g1 + lam == 0 and v3[1] > 0
    # N=4: {0,1,2} for lam < 2/3 (j=3 is clamped)
    for lam in [Fraction(0), Fraction(1, 10), Fraction(6, 23), Fraction(1, 2)]:
        v4 = [Fraction(1), (8 - 5 * lam) / 14, (6 - 9 * lam) / 28, Fraction(0), Fraction(0)]
        c4 = [v4[j] - 2 * v4[j + 1] + v4[j + 2] for j in range(3)]
        g1 = 2 * (c4[1] - 2 * c4[0])
        g2 = 2 * (c4[2] - 2 * c4[1] + c4[0])
        assert g1 + lam == 0 and g2 + lam == 0 and v4[1] > 0 and v4[2] > 0
    # N=5: Branch 3 jumps directly to Branch 6 at lam = 1/5 down to lam = 0 (j=4 clamped)
    for lam in [Fraction(0), Fraction(1, 10), Fraction(4, 35), Fraction(1, 5)]:
        v5 = [Fraction(1), (4 - 5 * lam) / 6, (22 - 65 * lam) / 60, (2 - 10 * lam) / 15, Fraction(0), Fraction(0)]
        c5 = [v5[j] - 2 * v5[j + 1] + v5[j + 2] for j in range(4)]
        for j in range(1, 4):
            g = 2 * (c5[j] - 2 * c5[j - 1] + (c5[j - 2] if j >= 2 else Fraction(0)))
            if v5[j] > 0:
                assert g + lam == 0
            else:
                assert abs(g) <= lam

    # Confirm N=6 below 2/25 activates v_4 = (2 - 25*lam)/22 > 0
    for lam in [Fraction(0), Fraction(1, 20), Fraction(2, 25)]:
        v6 = [
            Fraction(1),
            (16 - 35 * lam) / 22,
            (52 - 265 * lam) / 110,
            (14 - 120 * lam) / 55,
            (2 - 25 * lam) / 22,
            Fraction(0),
            Fraction(0),
        ]
        c6 = [v6[j] - 2 * v6[j + 1] + v6[j + 2] for j in range(5)]
        for j in range(1, 5):
            g = 2 * (c6[j] - 2 * c6[j - 1] + (c6[j - 2] if j >= 2 else Fraction(0)))
            if v6[j] > 0:
                assert g + lam == 0
            else:
                assert abs(g) <= lam

    # Confirm N>=7 B7 birth on [16/223, 4/35) with exact F7(lam)
    for lam in [Fraction(16, 223), Fraction(1, 12), Fraction(1, 10), Fraction(11, 100)]:
        x = (56 - 75 * lam) / 83
        y = (126 - 397 * lam) / 332
        z = (24 - 127 * lam) / 166
        r = (35 * lam - 4) / 166
        assert r < 0 and x > 0 and y > 0 and z > 0
        F7 = (20 + 1476 * lam - 1021 * lam ** 2) / 664
        for N in [7, 10, 12]:
            v = [Fraction(1), x, y, z, Fraction(0), r] + [Fraction(0)] * (N - 5)
            u = list(reversed(v))
            assert bending_energy_exact(u) + lam * l1_exact(u) == F7
            c = [v[j] - 2 * v[j + 1] + v[j + 2] for j in range(N - 1)]
            for j in range(1, N - 1):
                g = 2 * (c[j] - 2 * c[j - 1] + (c[j - 2] if j >= 2 else Fraction(0)))
                if v[j] > 0:
                    assert g + lam == 0
                elif v[j] < 0:
                    assert g - lam == 0
                else:
                    assert abs(g) <= lam
    # 50-digit mpmath evaluation of exact endpoint rational constants
    expected = [
        (mp.mpf(4), mp.mpf(1) / 5),
        (mp.mpf(2) / 3, mp.mpf(9) / 10),
        (mp.mpf(6) / 23, mp.mpf(529) / 272),
        (mp.mpf(7) / 40, mp.mpf(1280) / 477),
        (mp.mpf(2) / 13, mp.mpf(845) / 284),
        (mp.mpf(4) / 35, mp.mpf(2450) / 647),
    ]
    for l_mp, c_mp in expected:
        l_fr = Fraction(4, 1) if l_mp == 4 else (
            Fraction(2, 3) if abs(l_mp - mp.mpf(2) / 3) < 1e-40 else (
                Fraction(6, 23) if abs(l_mp - mp.mpf(6) / 23) < 1e-40 else (
                    Fraction(7, 40) if abs(l_mp - mp.mpf(7) / 40) < 1e-40 else (
                        Fraction(2, 13) if abs(l_mp - mp.mpf(2) / 13) < 1e-40 else Fraction(4, 35)
                    )
                )
            )
        )
        _, _, invC = branch_info(l_fr)
        c_50 = mp.mpf(invC.denominator) / mp.mpf(invC.numerator)
        assert abs(c_50 - c_mp) < mp.mpf("1e-48")
    print("[4] Small chains (N=2..6), B7 on [16/223, 4/35), and 50-digit rational endpoints: PASS")


if __name__ == "__main__":
    verify_kkt_and_bregman()
    verify_adversarial_signed_vectors()
    verify_nonneg_vs_signed_island()
    verify_small_N_and_below_4_35()
    print("ALL VERIFY CHECKS PASS")
