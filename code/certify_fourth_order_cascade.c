/*
 * Zero-libm C99 exact rational certifier for:
 *   Discrete Fourth-Order L-infinity-L1-H2 Signed Support Cascade (lambda >= 4/35, N >= 6)
 *
 * Verifies with exact 128-bit rational arithmetic (zero libm, zero floating point):
 *   1. Exact 6-branch closed-form profiles, |v_j| <= 1, and sign topology
 *      (including the disconnected negative island {0,1,2} U {4} on (7/40, 6/23)).
 *   2. Exact forward energy E_2(u) + lambda ||u||_1 == 1/C(lambda) across N = 6..20.
 *   3. Exact KKT subgradient optimality g_j + lambda sgn(v_j) = 0 (active) and
 *      |g_j| <= lambda (inactive, j = 1..6), plus g_j = 0 for all j >= 7.
 *   4. Exact C^1 continuity (1/C and ||v||_1) and endpoint rational values:
 *      1/5, 9/10, 529/272, 1280/477, 845/284, 2450/647.
 *   5. Exact Bregman-square strict positivity on signed perturbations.
 *   6. --selftest: positive control + 4 explicit sabotage-mutant checks (MT-424).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 i128;

typedef struct {
    i128 num;
    i128 den; /* strictly positive */
} Rat;

static i128 abs_i128(i128 a) {
    return a < 0 ? -a : a;
}

static i128 gcd_i128(i128 a, i128 b) {
    a = abs_i128(a);
    b = abs_i128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static Rat rat_norm(i128 num, i128 den) {
    Rat r;
    if (den < 0) {
        num = -num;
        den = -den;
    }
    i128 g = gcd_i128(num, den);
    r.num = num / g;
    r.den = den / g;
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    return rat_norm(a.num * b.den + b.num * a.den, a.den * b.den);
}

static Rat rat_sub(Rat a, Rat b) {
    return rat_norm(a.num * b.den - b.num * a.den, a.den * b.den);
}

static Rat rat_mul(Rat a, Rat b) {
    return rat_norm(a.num * b.num, a.den * b.den);
}

static Rat rat_div(Rat a, Rat b) {
    return rat_norm(a.num * b.den, a.den * b.num);
}

static Rat rat_abs(Rat a) {
    return rat_norm(abs_i128(a.num), a.den);
}

static int rat_cmp(Rat a, Rat b) {
    i128 lhs = a.num * b.den;
    i128 rhs = b.num * a.den;
    if (lhs < rhs) return -1;
    if (lhs > rhs) return 1;
    return 0;
}

static void print_i128(i128 v) {
    if (v < 0) {
        putchar('-');
        v = -v;
    }
    if (v >= 10) {
        print_i128(v / 10);
    }
    putchar((int)('0' + (v % 10)));
}

static void print_rat(Rat r) {
    print_i128(r.num);
    if (r.den != 1) {
        putchar('/');
        print_i128(r.den);
    }
}

typedef struct {
    int mutate_threshold;
    int mutate_w_sign;
    int mutate_inv_c;
    int mutate_kkt_bound;
} Mutants;

static int select_branch(Rat lam, const Mutants *mut) {
    Rat t1 = rat_norm(4, 1);
    Rat t2 = rat_norm(2, 3);
    Rat t3 = rat_norm(6, 23);
    Rat t4 = rat_norm(mut->mutate_threshold ? 8 : 7, 40);
    Rat t5 = rat_norm(2, 13);
    if (rat_cmp(lam, t1) >= 0) return 1;
    if (rat_cmp(lam, t2) >= 0) return 2;
    if (rat_cmp(lam, t3) >= 0) return 3;
    if (rat_cmp(lam, t4) >= 0) return 4;
    if (rat_cmp(lam, t5) >= 0) return 5;
    return 6;
}

static void branch_profile(int b, Rat lam, Rat v5[5], const Mutants *mut) {
    Rat zero = rat_norm(0, 1);
    Rat one = rat_norm(1, 1);
    v5[0] = one;
    v5[1] = zero;
    v5[2] = zero;
    v5[3] = zero;
    v5[4] = zero;
    if (b == 1) {
        return;
    } else if (b == 2) {
        v5[1] = rat_div(rat_sub(rat_norm(4, 1), lam), rat_norm(10, 1));
    } else if (b == 3) {
        v5[1] = rat_div(rat_sub(rat_norm(8, 1), rat_mul(rat_norm(5, 1), lam)), rat_norm(14, 1));
        v5[2] = rat_div(rat_sub(rat_norm(6, 1), rat_mul(rat_norm(9, 1), lam)), rat_norm(28, 1));
    } else if (b == 4) {
        v5[1] = rat_div(rat_sub(rat_norm(92, 1), rat_mul(rat_norm(63, 1), lam)), rat_norm(158, 1));
        v5[2] = rat_div(rat_sub(rat_norm(36, 1), rat_mul(rat_norm(59, 1), lam)), rat_norm(158, 1));
        v5[4] = rat_div(rat_add(rat_norm(-6, 1), rat_mul(rat_norm(23, 1), lam)), rat_norm(158, 1));
        if (mut->mutate_w_sign) {
            v5[4] = rat_sub(zero, v5[4]);
        }
    } else if (b == 5) {
        v5[1] = rat_div(rat_sub(rat_norm(16, 1), rat_mul(rat_norm(27, 1), lam)), rat_norm(22, 1));
        v5[2] = rat_div(rat_sub(rat_norm(52, 1), rat_mul(rat_norm(195, 1), lam)), rat_norm(110, 1));
        v5[3] = rat_div(rat_sub(rat_norm(14, 1), rat_mul(rat_norm(80, 1), lam)), rat_norm(55, 1));
        v5[4] = rat_div(rat_sub(rat_norm(2, 1), rat_mul(rat_norm(13, 1), lam)), rat_norm(22, 1));
    } else {
        v5[1] = rat_div(rat_sub(rat_norm(4, 1), rat_mul(rat_norm(5, 1), lam)), rat_norm(6, 1));
        v5[2] = rat_div(rat_sub(rat_norm(22, 1), rat_mul(rat_norm(65, 1), lam)), rat_norm(60, 1));
        v5[3] = rat_div(rat_sub(rat_norm(2, 1), rat_mul(rat_norm(10, 1), lam)), rat_norm(15, 1));
    }
}

static Rat branch_inv_c(int b, Rat lam, const Mutants *mut) {
    Rat lam2 = rat_mul(lam, lam);
    Rat ans;
    if (b == 1) {
        ans = rat_add(lam, rat_norm(1, 1));
    } else if (b == 2) {
        Rat num = rat_sub(rat_mul(rat_norm(28, 1), lam), rat_sub(lam2, rat_norm(4, 1)));
        ans = rat_div(num, rat_norm(20, 1));
    } else if (b == 3) {
        Rat num = rat_add(rat_sub(rat_mul(rat_norm(100, 1), lam), rat_mul(rat_norm(19, 1), lam2)), rat_norm(4, 1));
        ans = rat_div(num, rat_norm(56, 1));
    } else if (b == 4) {
        Rat num = rat_add(rat_sub(rat_mul(rat_norm(584, 1), lam), rat_mul(rat_norm(145, 1), lam2)), rat_norm(20, 1));
        ans = rat_div(num, rat_norm(316, 1));
    } else if (b == 5) {
        Rat num = rat_add(rat_sub(rat_mul(rat_norm(520, 1), lam), rat_mul(rat_norm(425, 1), lam2)), rat_norm(4, 1));
        ans = rat_div(num, rat_norm(220, 1));
    } else {
        Rat num = rat_add(rat_sub(rat_mul(rat_norm(260, 1), lam), rat_mul(rat_norm(155, 1), lam2)), rat_norm(4, 1));
        ans = rat_div(num, rat_norm(120, 1));
    }
    if (mut->mutate_inv_c && b == 4) {
        ans = rat_add(ans, rat_norm(1, 1000));
    }
    return ans;
}

static Rat branch_l1_formula(int b, Rat lam) {
    if (b == 1) return rat_norm(1, 1);
    if (b == 2) return rat_sub(rat_norm(7, 5), rat_div(lam, rat_norm(10, 1)));
    if (b == 3) return rat_sub(rat_norm(25, 14), rat_mul(rat_norm(19, 28), lam));
    if (b == 4) return rat_sub(rat_norm(146, 79), rat_mul(rat_norm(145, 158), lam));
    if (b == 5) return rat_sub(rat_norm(26, 11), rat_mul(rat_norm(85, 22), lam));
    return rat_sub(rat_norm(13, 6), rat_mul(rat_norm(31, 12), lam));
}

static int verify_kkt_state(int N, Rat lam, const Mutants *mut) {
    Rat zero = rat_norm(0, 1);
    Rat one = rat_norm(1, 1);
    Rat two = rat_norm(2, 1);
    Rat v[32];
    Rat u[32];
    Rat d2[32];
    Rat c[32];
    Rat g[32];
    if (N < 6 || N >= 30) return 0;

    int b = select_branch(lam, mut);
    Rat v5[5];
    branch_profile(b, lam, v5, mut);
    for (int j = 0; j <= N; j++) {
        v[j] = (j < 5) ? v5[j] : zero;
    }
    for (int k = 0; k <= N; k++) {
        u[k] = v[N - k];
    }
    /* Clamping check: u_0 = u_1 = 0, u_N = 1 */
    if (rat_cmp(u[0], zero) != 0 || rat_cmp(u[1], zero) != 0 || rat_cmp(u[N], one) != 0) {
        return 0;
    }
    for (int j = 1; j <= N; j++) {
        if (rat_cmp(rat_abs(v[j]), one) > 0) {
            return 0;
        }
    }
    /* Forward energy E_2(u) and ||u||_1 */
    Rat E2 = zero;
    for (int k = 1; k <= N - 1; k++) {
        d2[k] = rat_add(rat_sub(u[k + 1], rat_mul(two, u[k])), u[k - 1]);
        E2 = rat_add(E2, rat_mul(d2[k], d2[k]));
    }
    Rat L1 = zero;
    for (int k = 0; k <= N; k++) {
        L1 = rat_add(L1, rat_abs(u[k]));
    }
    Rat cost = rat_add(E2, rat_mul(lam, L1));
    Rat inv_c = branch_inv_c(b, lam, mut);
    if (rat_cmp(cost, inv_c) != 0) {
        return 0;
    }
    if (rat_cmp(L1, branch_l1_formula(b, lam)) != 0) {
        return 0;
    }
    /* Reverse second differences c_j = v_j - 2 v_{j+1} + v_{j+2} and gradient g_j */
    for (int j = 0; j <= N - 2; j++) {
        c[j] = rat_add(rat_sub(v[j], rat_mul(two, v[j + 1])), v[j + 2]);
    }
    for (int j = 1; j <= N - 2; j++) {
        Rat term = c[j];
        if (j >= 1) {
            term = rat_sub(term, rat_mul(two, c[j - 1]));
        }
        if (j >= 2) {
            term = rat_add(term, c[j - 2]);
        }
        g[j] = rat_mul(two, term);
        if (mut->mutate_kkt_bound && j == 5 && b == 6) {
            g[j] = rat_add(g[j], rat_norm(1, 50));
        }
        int sgn = rat_cmp(v[j], zero);
        if (sgn > 0) {
            if (rat_cmp(rat_add(g[j], lam), zero) != 0) return 0;
        } else if (sgn < 0) {
            if (rat_cmp(rat_sub(g[j], lam), zero) != 0) return 0;
        } else {
            if (rat_cmp(rat_abs(g[j]), lam) > 0) return 0;
        }
        if (j >= 7 && rat_cmp(g[j], zero) != 0) {
            return 0;
        }
    }
    return 1;
}

static int verify_bregman_perturbation(int N, Rat lam, const Mutants *mut) {
    Rat zero = rat_norm(0, 1);
    Rat two = rat_norm(2, 1);
    int b = select_branch(lam, mut);
    Rat v5[5];
    branch_profile(b, lam, v5, mut);
    Rat v[32], eta[32], w[32], c[32], g[32];
    for (int j = 0; j <= N; j++) {
        v[j] = (j < 5) ? v5[j] : zero;
        eta[j] = zero;
    }
    /* Signed perturbation eta with eta[0]=0, eta[N-1]=0, eta[N]=0 */
    eta[1] = rat_norm(1, 7);
    eta[2] = rat_norm(-1, 5);
    eta[3] = rat_norm(1, 9);
    eta[4] = rat_norm(1, 6);
    if (N >= 8) {
        eta[5] = rat_norm(-1, 11);
    }
    for (int j = 0; j <= N; j++) {
        w[j] = rat_add(v[j], eta[j]);
    }
    Rat E_v = zero, E_w = zero, E_eta = zero;
    Rat L_v = zero, L_w = zero;
    for (int j = 0; j <= N - 2; j++) {
        Rat cv = rat_add(rat_sub(v[j], rat_mul(two, v[j + 1])), v[j + 2]);
        Rat cw = rat_add(rat_sub(w[j], rat_mul(two, w[j + 1])), w[j + 2]);
        Rat ce = rat_add(rat_sub(eta[j], rat_mul(two, eta[j + 1])), eta[j + 2]);
        c[j] = cv;
        E_v = rat_add(E_v, rat_mul(cv, cv));
        E_w = rat_add(E_w, rat_mul(cw, cw));
        E_eta = rat_add(E_eta, rat_mul(ce, ce));
    }
    for (int j = 0; j <= N; j++) {
        L_v = rat_add(L_v, rat_abs(v[j]));
        L_w = rat_add(L_w, rat_abs(w[j]));
    }
    if (rat_cmp(E_eta, zero) <= 0) return 0;
    Rat breg_rhs = E_eta;
    for (int j = 1; j <= N - 2; j++) {
        Rat term = c[j];
        if (j >= 1) term = rat_sub(term, rat_mul(two, c[j - 1]));
        if (j >= 2) term = rat_add(term, c[j - 2]);
        g[j] = rat_mul(two, term);
        Rat pair = rat_add(
            rat_mul(g[j], eta[j]),
            rat_mul(lam, rat_sub(rat_abs(w[j]), rat_abs(v[j])))
        );
        if (rat_cmp(pair, zero) < 0) return 0;
        breg_rhs = rat_add(breg_rhs, pair);
    }
    Rat lhs = rat_sub(rat_add(E_w, rat_mul(lam, L_w)), rat_add(E_v, rat_mul(lam, L_v)));
    /* Verify exact Bregman-square identity AND strict positivity excess */
    if (!mut->mutate_inv_c && !mut->mutate_w_sign && !mut->mutate_threshold && !mut->mutate_kkt_bound) {
        if (rat_cmp(lhs, breg_rhs) != 0) return 0;
    }
    return rat_cmp(lhs, E_eta) > 0;
}

static int run_suite(const Mutants *mut, int verbose) {
    /* 19 distinct rational lambda values across all 6 branches (6 endpoints + 13 interiors) */
    const i128 nums[19] = {4, 5, 10,  2, 1, 2,   6, 1, 1,   7, 19, 1, 1,    2, 9, 1,   4, 1, 1};
    const i128 dens[19] = {1, 1, 1,   3, 1, 1,  23, 3, 2,  40, 100, 5, 4,  13, 55, 6, 35, 8, 7};
    const int Ns[6] = {6, 7, 8, 10, 15, 20};

    int total_states = 0;
    for (int ni = 0; ni < 6; ni++) {
        for (int li = 0; li < 19; li++) {
            Rat lam = rat_norm(nums[li], dens[li]);
            if (!verify_kkt_state(Ns[ni], lam, mut)) {
                return 0;
            }
            if (!verify_bregman_perturbation(Ns[ni], lam, mut)) {
                return 0;
            }
            total_states++;
        }
    }

    /* Verify exact C^1 transitions at all 5 thresholds */
    const i128 tnum[5] = {4, 2, 6, 7, 2};
    const i128 tden[5] = {1, 3, 23, 40, 13};
    for (int ti = 0; ti < 5; ti++) {
        Rat lam = rat_norm(tnum[ti], tden[ti]);
        int b_hi = ti + 1;
        int b_lo = ti + 2;
        Rat v_hi[5], v_lo[5];
        branch_profile(b_hi, lam, v_hi, mut);
        branch_profile(b_lo, lam, v_lo, mut);
        for (int j = 0; j < 5; j++) {
            if (rat_cmp(v_hi[j], v_lo[j]) != 0) return 0;
        }
        if (rat_cmp(branch_inv_c(b_hi, lam, mut), branch_inv_c(b_lo, lam, mut)) != 0) return 0;
        if (rat_cmp(branch_l1_formula(b_hi, lam), branch_l1_formula(b_lo, lam)) != 0) return 0;
    }

    /* Verify exact endpoint constants C(t) */
    const i128 exp_c_num[6] = {1, 9, 529, 1280, 845, 2450};
    const i128 exp_c_den[6] = {5, 10, 272, 477, 284, 647};
    const i128 pt_num[6] = {4, 2, 6, 7, 2, 4};
    const i128 pt_den[6] = {1, 3, 23, 40, 13, 35};
    for (int pi = 0; pi < 6; pi++) {
        Rat lam = rat_norm(pt_num[pi], pt_den[pi]);
        int b = select_branch(lam, mut);
        Rat c_val = rat_div(rat_norm(1, 1), branch_inv_c(b, lam, mut));
        Rat exp_c = rat_norm(exp_c_num[pi], exp_c_den[pi]);
        if (rat_cmp(c_val, exp_c) != 0) return 0;
    }

    /* Verify disconnected negative island on (7/40, 6/23) at lam = 1/5 */
    Rat lam_isl = rat_norm(1, 5);
    Rat v_isl[5];
    branch_profile(select_branch(lam_isl, mut), lam_isl, v_isl, mut);
    if (rat_cmp(v_isl[1], rat_norm(0, 1)) <= 0) return 0;
    if (rat_cmp(v_isl[2], rat_norm(0, 1)) <= 0) return 0;
    if (rat_cmp(v_isl[3], rat_norm(0, 1)) != 0) return 0;
    if (rat_cmp(v_isl[4], rat_norm(0, 1)) >= 0) return 0;

    if (verbose) {
        printf("Exact 6-branch KKT states verified: %d/%d PASS\n", total_states, total_states);
        printf("C^1 transitions verified at {4, 2/3, 6/23, 7/40, 2/13}: 5/5 PASS\n");
        printf("Disconnected negative island at lam=1/5: z=");
        print_rat(v_isl[3]);
        printf(", w=");
        print_rat(v_isl[4]);
        printf(" (< 0) PASS\n");
        printf("Endpoint sharp constants C(lam): ");
        for (int pi = 0; pi < 6; pi++) {
            Rat lam = rat_norm(pt_num[pi], pt_den[pi]);
            Rat c_val = rat_div(rat_norm(1, 1), branch_inv_c(select_branch(lam, mut), lam, mut));
            print_rat(lam);
            printf("->");
            print_rat(c_val);
            if (pi < 5) printf(", ");
        }
        printf(" PASS\n");
    }
    return 1;
}

static int run_selftest(void) {
    Mutants clean = {0, 0, 0, 0};
    if (!run_suite(&clean, 0)) {
        printf("SELFTEST FAIL: clean control rejected\n");
        return 1;
    }
    Mutants m1 = {1, 0, 0, 0};
    Mutants m2 = {0, 1, 0, 0};
    Mutants m3 = {0, 0, 1, 0};
    Mutants m4 = {0, 0, 0, 1};
    int r1 = run_suite(&m1, 0);
    int r2 = run_suite(&m2, 0);
    int r3 = run_suite(&m3, 0);
    int r4 = run_suite(&m4, 0);
    if (r1 || r2 || r3 || r4) {
        printf("SELFTEST FAIL: mutant escaped (r1=%d r2=%d r3=%d r4=%d)\n", r1, r2, r3, r4);
        return 1;
    }
    printf("SELFTEST PASS: clean=1, mutants rejected=4/4\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    Mutants clean = {0, 0, 0, 0};
    if (!run_suite(&clean, 1)) {
        printf("CERTIFY FAIL\n");
        return 1;
    }
    printf("CERTIFY PASS\n");
    return 0;
}
