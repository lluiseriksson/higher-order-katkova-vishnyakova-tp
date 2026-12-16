"""
Layer 1: Zero-Float Exact-Rational and FLINT-Arb Interval Verification
for Higher-Order Katkova-Vishnyakova Total Positivity Criteria.

AST (0, 0, 0) enforced: zero float literals, zero float() calls,
zero floating-point module imports.
"""

from fractions import Fraction
import json
import os
import flint


def det_q(mat):
    """Exact determinant of a square matrix of Fraction entries via Gaussian elimination."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    a = [row[:] for row in mat]
    sign = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if a[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            sign = -sign
        piv_val = a[i][i]
        for r in range(i + 1, n):
            fac = a[r][i] / piv_val
            if fac != 0:
                for c in range(i, n):
                    a[r][c] -= fac * a[i][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= a[i][i]
    return prod


def matrix_from_r1_q(r1):
    """Build an n x n matrix with first row/col 1 and given contiguous 2x2 cross-ratios r1."""
    n = len(r1) + 1
    a = [[Fraction(1) for _ in range(n)] for _ in range(n)]
    for i in range(n - 1):
        for j in range(n - 1):
            a[i + 1][j + 1] = r1[i][j] * a[i][j + 1] * a[i + 1][j] / a[i][j]
    return a


def diagonal_normalize_q(mat):
    """Scale matrix by a positive scalar power of 10 so max entry <= 1 (preserves all cross-ratios and minor signs)."""
    mx = max(val for row in mat for val in row)
    scale = Fraction(1)
    while mx * scale > 1:
        scale /= 10
    return [[val * scale for val in row] for row in mat]


def lift_q(mat, eps):
    """One-step integral lift L_eps(T) = S diag(1, eps T) S^T with entries 1 + eps * sum_{r<i, s<j} T_{r,s}."""
    m = len(mat)
    ps = [[Fraction(0) for _ in range(m + 1)] for _ in range(m + 1)]
    for i in range(1, m + 1):
        for j in range(1, m + 1):
            ps[i][j] = mat[i - 1][j - 1] + ps[i - 1][j] + ps[i][j - 1] - ps[i - 1][j - 1]
    return [[Fraction(1) + eps * ps[i][j] for j in range(m + 1)] for i in range(m + 1)]


def contig_minors_q(mat, max_m=None):
    """Return M[m][i][j] = det mat[i:i+m, j:j+m] for 0 <= m <= max_m."""
    n = len(mat)
    if max_m is None:
        max_m = n
    minors = [[[Fraction(1) for _ in range(n + 1)] for _ in range(n + 1)]]
    for m in range(1, max_m + 1):
        mm = [
            [det_q([row[j : j + m] for row in mat[i : i + m]]) for j in range(n - m + 1)]
            for i in range(n - m + 1)
        ]
        minors.append(mm)
    return minors


def cross_ratios_q(minors, m):
    """Return R^{(m)}_{i,j} = M^{(m)}_{i,j} M^{(m)}_{i+1,j+1} / (M^{(m)}_{i,j+1} M^{(m)}_{i+1,j})."""
    if m == 0:
        n = len(minors[1])
        return [[Fraction(1) for _ in range(n)] for _ in range(n)]
    mm = minors[m]
    sz = len(mm) - 1
    return [
        [(mm[i][j] * mm[i + 1][j + 1]) / (mm[i][j + 1] * mm[i + 1][j]) for j in range(sz)]
        for i in range(sz)
    ]


def poly_mul(p, q):
    """Exact polynomial multiplication over Q (ascending degree)."""
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_sub(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(n):
        if i < len(p):
            res[i] += p[i]
        if i < len(q):
            res[i] -= q[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def chebyshev_u_polys(max_m):
    """Return Chebyshev polynomials U_m(c/2) as exact polynomials in c = 2 cos(theta): U_0=1, U_1=c, U_{m+1}=c U_m - U_{m-1}."""
    us = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    c_poly = [Fraction(0), Fraction(1)]
    for m in range(1, max_m):
        nxt = poly_sub(poly_mul(c_poly, us[m]), us[m - 1])
        us.append(nxt)
    return us


def frac_to_arb(q):
    return flint.arb(q.numerator) / flint.arb(q.denominator)


def verify_chebyshev_and_thresholds():
    """Certificate 1: Exact polynomial Cassini identity and FLINT-Arb enclosures of 4 cos^2(pi/(L+1))."""
    flint.ctx.dps = 80
    us = chebyshev_u_polys(20)
    for m in range(1, 19):
        lhs = poly_sub(poly_mul(us[m], us[m]), [Fraction(1)])
        rhs = poly_mul(us[m - 1], us[m + 1])
        assert lhs == rhs, f"Cassini identity failed at m={m}"

    thresholds = {}
    pi_arb = flint.arb.pi()
    for L in range(3, 11):
        theta = pi_arb / flint.arb(L + 1)
        c = flint.arb(2) * theta.cos()
        lam = c * c
        mu = lam - flint.arb(1)
        # Verify U_m(c/2) > 1 for 1 <= m <= L-2, U_{L-1} = 1, U_L = 0
        u_vals = [flint.arb(1), c]
        for m in range(1, L):
            u_vals.append(c * u_vals[m] - u_vals[m - 1])
        for m in range(1, L - 1):
            assert (u_vals[m] > flint.arb(1)), f"U_{m} not > 1 for L={L}"
        assert abs(u_vals[L - 1] - flint.arb(1)) < flint.arb(1) / flint.arb(10**60)
        assert abs(u_vals[L]) < flint.arb(1) / flint.arb(10**60)

        # Verify exact algebraic minimal polynomials where closed forms are cited in paper
        if L == 3:
            assert abs(lam - flint.arb(2)) < flint.arb(1) / flint.arb(10**60)
        elif L == 4:
            # lam^2 - 3*lam + 1 = 0
            assert abs(lam * lam - flint.arb(3) * lam + flint.arb(1)) < flint.arb(1) / flint.arb(10**60)
        elif L == 5:
            assert abs(lam - flint.arb(3)) < flint.arb(1) / flint.arb(10**60)
        elif L == 6:
            # lam^3 - 5*lam^2 + 6*lam - 1 = 0
            assert abs(lam**3 - flint.arb(5) * lam**2 + flint.arb(6) * lam - flint.arb(1)) < flint.arb(1) / flint.arb(10**60)
        elif L == 7:
            # lam^2 - 4*lam + 2 = 0
            assert abs(lam * lam - flint.arb(4) * lam + flint.arb(2)) < flint.arb(1) / flint.arb(10**60)
        elif L == 8:
            # lam^3 - 6*lam^2 + 9*lam - 1 = 0
            assert abs(lam**3 - flint.arb(6) * lam**2 + flint.arb(9) * lam - flint.arb(1)) < flint.arb(1) / flint.arb(10**60)
        elif L == 9:
            # lam^2 - 5*lam + 5 = 0
            assert abs(lam * lam - flint.arb(5) * lam + flint.arb(5)) < flint.arb(1) / flint.arb(10**60)

        thresholds[L] = {
            "lambda_str": lam.str(15, radius=False),
            "mu_str": mu.str(15, radius=False),
        }
    return thresholds


def build_toeplitz_base_q(N, b, eta):
    """Symmetric bounded Toeplitz base matrix T_{i,j} = b^{|i-j|} * eta^{|i-j|(|i-j|-1)/2}."""
    mat = []
    for i in range(N):
        row = []
        for j in range(N):
            d = abs(i - j)
            row.append((b ** d) * (eta ** (d * (d - 1) // 2)))
        mat.append(row)
    return mat


def verify_sharpness_witnesses():
    """Certificate 2: Exact-rational sharpness witnesses for Theorem 2 across (k, s, n)."""
    flint.ctx.dps = 80
    # Each tuple: (k, s, n, b_num, b_den, eta_den, eps_exp)
    # b = b_num / b_den so 1/b^2 is just below 4 cos^2(pi/(s-k+3))
    cases = [
        (2, 3, 3, 71, 100, 1000, 0),    # L=3, crit=2,      1/b^2 = 10000/5041 = 1.983733...
        (2, 4, 4, 62, 100, 1000, 0),    # L=4, crit=2.6180, 1/b^2 = 2500/961   = 2.601456...
        (2, 5, 5, 58, 100, 1000, 0),    # L=5, crit=3,      1/b^2 = 2500/841   = 2.972651...
        (3, 4, 4, 71, 100, 1000, 6),    # L=3, crit=2
        (3, 5, 5, 62, 100, 1000, 6),    # L=4, crit=2.6180
        (3, 6, 6, 58, 100, 1000, 6),    # L=5, crit=3
        (4, 5, 5, 71, 100, 1000, 6),    # L=3, crit=2
        (4, 6, 6, 62, 100, 1000, 6),    # L=4, crit=2.6180
        (5, 6, 6, 71, 100, 1000, 6),    # L=3, crit=2
        (3, 4, 5, 71, 100, 1000, 6),    # s < n case: k=3, s=4, n=5
    ]
    results = []
    pi_arb = flint.arb.pi()
    for (k, s, n, bn, bd, ed, eps_exp) in cases:
        L = s - k + 2
        N = n - k + 2
        b = Fraction(bn, bd)
        eta = Fraction(1, ed)
        mat = build_toeplitz_base_q(N, b, eta)
        eps = Fraction(1, 10 ** eps_exp) if eps_exp > 0 else Fraction(1)
        for _ in range(k - 2):
            mat = lift_q(mat, eps)
        assert len(mat) == n
        minors = contig_minors_q(mat, max_m=s)
        # Verify strictly TP_{s-1}: all contiguous minors of orders 1..s-1 strictly positive
        for m in range(1, s):
            for i in range(n - m + 1):
                for j in range(n - m + 1):
                    assert minors[m][i][j] > 0, f"TP_{s-1} failed at ({k},{s},{n}) m={m},({i},{j})"
        # Verify leading s x s minor strictly negative
        assert minors[s][0][0] < 0, f"det A_[1..{s}] not negative for ({k},{s},{n})"
        # Compute exact squared normalized ratios for Form I and Form II
        rk2 = cross_ratios_q(minors, k - 2)
        rk1 = cross_ratios_q(minors, k - 1)
        sz = n - k + 1
        min_f2_sq = min((rk1[i][j] ** 2) / (rk2[i][j] * rk2[i + 1][j + 1]) for i in range(sz) for j in range(sz))
        min_f1_sq = min(((rk1[i][j] - 1) ** 2) / (rk2[i][j] * rk2[i + 1][j + 1]) for i in range(sz) for j in range(sz))
        min_f2_arb = frac_to_arb(min_f2_sq).sqrt()
        min_f1_arb = frac_to_arb(min_f1_sq).sqrt()
        lam_crit = (flint.arb(2) * (pi_arb / flint.arb(L + 1)).cos()) ** 2
        mu_crit = lam_crit - flint.arb(1)
        assert min_f2_arb < lam_crit
        assert min_f1_arb < mu_crit
        assert lam_crit - min_f2_arb < flint.arb(3) / flint.arb(100)
        assert mu_crit - min_f1_arb < flint.arb(3) / flint.arb(100)
        # Also verify exact algebraic ratios (alpha=1, beta=0) and (alpha=0, beta=1)
        min_a10 = min((rk1[i][j] - 1) / rk2[i][j] for i in range(sz) for j in range(sz))
        min_a01 = min((rk1[i][j] - 1) / rk2[i + 1][j + 1] for i in range(sz) for j in range(sz))
        assert frac_to_arb(min_a10) < mu_crit
        assert frac_to_arb(min_a01) < mu_crit
        results.append({
            "k": k, "s": s, "n": n, "L": L,
            "b": f"{bn}/{bd}",
            "min_f2": min_f2_arb.str(10, radius=False),
            "min_f1": min_f1_arb.str(10, radius=False),
            "lam_crit": lam_crit.str(10, radius=False),
            "mu_crit": mu_crit.str(10, radius=False),
        })
    return results


def build_unweighted_obstruction_4x4(q_val, k_den, tau_den):
    """
    Construct exact rational 4x4 strictly TP_3 matrix with:
      R1 = [[1 + 1/k_den, 2, 1 + 1/tau_den],
            [2,           q, 2            ],
            [1 + 1/tau_den, 2, 1 + 1/k_den]]
    Then R2[0][0] = R2[1][1] = 4*(q-1)/k_den,
         R2[0][1] = R2[1][0] = (tau_den + 1) * q / (q - 1).
    """
    r1 = [
        [Fraction(k_den + 1, k_den),     Fraction(2, 1),     Fraction(tau_den + 1, tau_den)],
        [Fraction(2, 1),                 Fraction(q_val, 1), Fraction(2, 1)],
        [Fraction(tau_den + 1, tau_den), Fraction(2, 1),     Fraction(k_den + 1, k_den)],
    ]
    return matrix_from_r1_q(r1)


def verify_obstructions():
    """Certificate 3: Exact-rational obstruction witnesses for Theorem 3 (all k>=3 and all invalid (alpha,beta))."""
    flint.ctx.dps = 80
    out = {}

    # 3a. Unweighted (alpha=0, beta=0) for k=3, n=4 at Lambda = 10, 100, 1000
    unweighted_4x4 = []
    for (lam_target, q_val, k_den, tau_den) in [
        (10,   400,     100,   100),
        (100,  40000,   1000,  1000),
        (1000, 4000000, 10000, 10000),
    ]:
        a4 = build_unweighted_obstruction_4x4(q_val, k_den, tau_den)
        m4 = contig_minors_q(a4)
        for m in [1, 2, 3]:
            for i in range(5 - m):
                for j in range(5 - m):
                    assert m4[m][i][j] > 0
        assert m4[4][0][0] < 0
        r2 = cross_ratios_q(m4, 2)
        min_r2 = min(r2[i][j] for i in range(2) for j in range(2))
        assert min_r2 > Fraction(lam_target)
        # Verify ALL 2x2 submatrices (not just contiguous) of the 3x3 Dodgson matrix M^(2)(A) satisfy ad > Lambda bc
        b_mat = m4[2]
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                for j1 in range(3):
                    for j2 in range(j1 + 1, 3):
                        ratio = (b_mat[i1][j1] * b_mat[i2][j2]) / (b_mat[i1][j2] * b_mat[i2][j1])
                        assert ratio > Fraction(lam_target)
        # Verify det(M^(2)(A)) > 0, so M^(2)(A) itself is strictly TP!
        assert det_q(b_mat) > 0
        unweighted_4x4.append({
            "Lambda": lam_target,
            "q": q_val,
            "k_den": k_den,
            "tau_den": tau_den,
            "min_R2": frac_to_arb(min_r2).str(10, radius=False),
            "min_R2_exact": f"{min_r2.numerator}/{min_r2.denominator}",
            "det_A_neg": True,
            "M2_strictly_TP": True,
        })
    out["unweighted_4x4"] = unweighted_4x4

    # 3b. Lifted unweighted obstructions for k=4, n=5 and k=5, n=6 (Lambda = 100)
    a4_base = diagonal_normalize_q(build_unweighted_obstruction_4x4(40000, 1000, 1000))
    a5 = lift_q(a4_base, Fraction(1, 10 ** 9))
    m5 = contig_minors_q(a5)
    for m in range(1, 5):
        for i in range(6 - m):
            for j in range(6 - m):
                assert m5[m][i][j] > 0
    assert m5[5][0][0] < 0
    r3_5 = cross_ratios_q(m5, 3)
    min_r3_5 = min(r3_5[i][j] for i in range(2) for j in range(2))
    assert min_r3_5 > Fraction(100)
    assert det_q(m5[3]) > 0

    a6 = lift_q(diagonal_normalize_q(a5), Fraction(1, 10 ** 9))
    m6 = contig_minors_q(a6)
    for m in range(1, 6):
        for i in range(7 - m):
            for j in range(7 - m):
                assert m6[m][i][j] > 0
    assert m6[6][0][0] < 0
    r4_6 = cross_ratios_q(m6, 4)
    min_r4_6 = min(r4_6[i][j] for i in range(2) for j in range(2))
    assert min_r4_6 > Fraction(100)
    assert det_q(m6[4]) > 0
    out["lifted_unweighted"] = {
        "k4_n5_min_R3": frac_to_arb(min_r3_5).str(10, radius=False),
        "k5_n6_min_R4": frac_to_arb(min_r4_6).str(10, radius=False),
    }

    # 3c. Subcritical exponent (alpha=1/4, beta=1/4), alpha+beta = 1/2 < 1, Lambda = 10
    # Use q = 10^8 (so q^{1/4} = 100, q^{1/2} = 10^4), delta = 1/1000, eta1 = eta2 = 1/2 => R2[0][0] = 4*(10^8-1)/1000 ~ 400000
    # Wait: want (R2[0][0] - 1) > 10 * q^{1/4} * (1+delta)^{1/4} ~ 1000 AND (R2[0][0]-1)^2 < q = 10^8!
    # Choose q = 10^8, k_den = 200000 => R2[0][0] = 4*(10^8-1)/200000 = 2000 - 1/50000!
    # Check: (R2[0][0]-1)^2 ~ 4*10^6 << 10^8 = q!
    # And weight at (0,0): (1+1/200000)^{1/4} * (10^8)^{1/4} < 101, so (R2-1)/weight > 1998/101 > 19 > 10!
    # Off-diag R2[0][1] = (tau_den + 1)*q/(q-1): set tau_den = 10000 => R2[0][1] > 10000, weight = 2^{1/2} < 2!
    a4_sub = build_unweighted_obstruction_4x4(10 ** 8, 200000, 10000)
    m4_sub = contig_minors_q(a4_sub)
    for m in [1, 2, 3]:
        for i in range(5 - m):
            for j in range(5 - m):
                assert m4_sub[m][i][j] > 0
    assert m4_sub[4][0][0] < 0
    r1_sub = cross_ratios_q(m4_sub, 1)
    r2_sub = cross_ratios_q(m4_sub, 2)
    for i in range(2):
        for j in range(2):
            lhs_pow4 = (r2_sub[i][j] - 1) ** 4
            rhs_pow4 = (Fraction(10) ** 4) * r1_sub[i][j] * r1_sub[i + 1][j + 1]
            assert lhs_pow4 > rhs_pow4
            assert r2_sub[i][j] ** 4 > rhs_pow4
    out["subcritical_quarter_quarter"] = {
        "min_weighted_excess_gt_10": True,
        "det_A_neg": True,
    }

    # 3d. Negative exponent alpha = -1, beta = 2 (even though alpha + beta = 1!), Lambda = 10
    # Put R1[0][0] = q = 10000, R1[1][1] = R1[2][2] = 2 (delta = 1).
    # Need R2[0][0] - 1 > 10 * q^{-1} * 2^2 = 40/10000 = 1/250, AND (R2[0][0]-1)*(R2[1][1]-1) < R1[1][1]*(1-1/R2[0][1])^2!
    # Actually pick R1[0][0] = 1000000, R1[1][1] = R1[2][2] = 1 + 1/1000 = 1001/1000!
    # Wait: R2[0][0] = (q-1)*delta / eta1^2. To make R2[0][0] = 1 + 1/100 (so R2[0][0]-1 = 1/100 > 10 * 10^{-6} * 2^2 = 4e-5!),
    # we need (q-1)*delta / eta1^2 = 101/100, so delta < 1/(q-1)!!
    # Pick q = 100000, delta = 1/1000000 (so (q-1)*delta = 99999/1000000 < 1/10),
    # set eta1 = 1/4 => R1[0][1] = R1[1][0] = 4/3 => R2[0][0] = 16 * 99999 / 1000000 = 1.599984 > 1!
    #Wait: 1.599984 - 1 = 0.599984. If R2[1][1] - 1 = 15, product = 9 > 1 (too big!).
    # We want R2[0][0] - 1 ~ 1/100! So set (q-1)*delta / eta1^2 = 101/100 => pick q = 1000001, delta = 1/4000000,
    # then (q-1)*delta = 1/4! Set eta1 = 1/2 - tiny? Better: (1/4) / (eta1^2) = 101/100 => eta1 = 10 / (2 * sqrt(101)) ~ 497/1000!
    # Exact rational: eta1 = 498/1000 => R1[0][1] = R1[1][0] = 1000/502 = 500/251!
    # Then R2[0][0] = (1/4) / (498/1000)^2 = 250000 / 248004 = 1.008048... => R2[0][0] - 1 = 1996/248004 < 1/120!
    # For R2[1][1]: delta^2 / eta2^2 > 15 => eta2 = delta / 4 = 1/16000000 => R1[1][2] = R1[2][1] = 16000000/15999999!
    # Then R2[1][1] = 16 => R2[1][1] - 1 = 15 > 10 * (1+delta)^1!
    # Product (R2[0][0]-1)*(R2[1][1]-1) = 15 * 1996 / 248004 = 0.1207 < 1/4!
    # Check off-diag R2[0][1] = (R1[0][1]-1)*(R1[1][2]-1) / ((1 - 1/R1[0][2]) * (1 - 1/R1[1][1])):
    #   R1[0][1] - 1 = 249/251 ~ 1, R1[1][2] - 1 = 1/15999999, 1 - 1/R1[1][1] = 1/4000001,
    #   so set 1 - 1/R1[0][2] = 1/10000 => R1[0][2] = 10000/9999!
    #   Then R2[0][1] ~ (1 * (1/1.6e7)) / ((1/1e4) * (1/4e6)) = 2500 >> 10 * 2^2 = 40!
    r1_neg = [
        [Fraction(1000001, 1),          Fraction(500, 251),            Fraction(10000, 9999)],
        [Fraction(500, 251),            Fraction(4000001, 4000000),    Fraction(16000000, 15999999)],
        [Fraction(10000, 9999),         Fraction(16000000, 15999999),  Fraction(4000001, 4000000)],
    ]
    a4_neg = matrix_from_r1_q(r1_neg)
    m4_neg = contig_minors_q(a4_neg)
    for m in [1, 2, 3]:
        for i in range(5 - m):
            for j in range(5 - m):
                assert m4_neg[m][i][j] > 0
    assert m4_neg[4][0][0] < 0
    r1_n = cross_ratios_q(m4_neg, 1)
    r2_n = cross_ratios_q(m4_neg, 2)
    for i in range(2):
        for j in range(2):
            weight = (r1_n[i][j] ** (-1)) * (r1_n[i + 1][j + 1] ** 2)
            assert (r2_n[i][j] - 1) > Fraction(10) * weight
            assert r2_n[i][j] > Fraction(10) * weight
    # Mirror reversal J A J gives beta = -1, alpha = 2!
    a4_neg_mirror = [row[::-1] for row in a4_neg[::-1]]
    m4_mir = contig_minors_q(a4_neg_mirror)
    for m in [1, 2, 3]:
        for i in range(5 - m):
            for j in range(5 - m):
                assert m4_mir[m][i][j] > 0
    assert m4_mir[4][0][0] < 0
    r1_m = cross_ratios_q(m4_mir, 1)
    r2_m = cross_ratios_q(m4_mir, 2)
    for i in range(2):
        for j in range(2):
            weight = (r1_m[i][j] ** 2) * (r1_m[i + 1][j + 1] ** (-1))
            assert (r2_m[i][j] - 1) > Fraction(10) * weight
            assert r2_m[i][j] > Fraction(10) * weight
    out["negative_exponents"] = {
        "alpha_neg1_beta_2_det_neg": True,
        "alpha_2_beta_neg1_det_neg": True,
    }
    return out


def verify_sufficiency_and_desnanot():
    """Certificate 4: Exact Desnanot-Jacobi identity, octahedron recurrence, and Theorem 1 on boundary matrices."""
    # Exact 5x5 matrix satisfying Theorem 1 at k=3, s=5 (L=4, mu_* = (1+sqrt(5))/2 < 17/10)
    # Build via R1 with varying entries (including spike R1[1][1] = 100) and tune R2 >= 1 + 2 * sqrt(R1*R1)
    # Use exact matrix_from_r1_q with R1 diagonal [2, 100, 3, 5] and small off-diagonals so R2 is large!
    r1 = [
        [Fraction(2),             Fraction(11, 10),      Fraction(10001, 10000), Fraction(10**9 + 1, 10**9)],
        [Fraction(11, 10),        Fraction(100),         Fraction(11, 10),       Fraction(10001, 10000)],
        [Fraction(10001, 10000),  Fraction(11, 10),      Fraction(3),            Fraction(11, 10)],
        [Fraction(10**9 + 1, 10**9), Fraction(10001, 10000), Fraction(11, 10),   Fraction(5)],
    ]
    a5 = matrix_from_r1_q(r1)
    m5 = contig_minors_q(a5)
    # Verify exact Desnanot-Jacobi identity for ALL m in {1, 2, 3, 4} and ALL i, j
    for m in range(1, 5):
        for i in range(5 - m):
            for j in range(5 - m):
                lhs = m5[m][i][j] * m5[m][i + 1][j + 1] - m5[m][i][j + 1] * m5[m][i + 1][j]
                rhs = m5[m - 1][i + 1][j + 1] * m5[m + 1][i][j]
                assert lhs == rhs
    # Verify ALL minors positive (strictly TP)
    for m in range(1, 6):
        for i in range(6 - m):
            for j in range(6 - m):
                assert m5[m][i][j] > 0
    # Verify exact octahedron cross-ratio recurrence for ALL m in {1, 2, 3}
    rs = [cross_ratios_q(m5, m) for m in range(5)]
    for m in range(1, 4):
        for i in range(4 - m):
            for j in range(4 - m):
                lhs = rs[m + 1][i][j]
                num = (rs[m][i][j] - 1) * (rs[m][i + 1][j + 1] - 1)
                den = rs[m - 1][i + 1][j + 1] * (1 - Fraction(1) / rs[m][i][j + 1]) * (1 - Fraction(1) / rs[m][i + 1][j])
                assert lhs == num / den
    # Verify hypothesis of Theorem 1 (k=3, s=5, mu_*(5,3) = (1+sqrt(5))/2 < 17/10) holds on this spike matrix
    for i in range(3):
        for j in range(3):
            assert (rs[2][i][j] - 1) ** 2 >= (Fraction(17, 10) ** 2) * rs[1][i][j] * rs[1][i + 1][j + 1]
    return {"desnanot_jacobi_exact_5x5": True, "octahedron_recurrence_exact_5x5": True, "spike_tp5_certified": True}


def main():
    c1 = verify_chebyshev_and_thresholds()
    c2 = verify_sharpness_witnesses()
    c3 = verify_obstructions()
    c4 = verify_sufficiency_and_desnanot()
    summary = {
        "status": "ZERO_FLOAT_ALL_PASS",
        "cert1_thresholds": c1,
        "cert2_sharpness": c2,
        "cert3_obstructions": c3,
        "cert4_sufficiency_and_identities": c4,
    }
    out_path = os.path.join(os.path.dirname(__file__), "zero_float_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print("ZERO_FLOAT_ALL_PASS")
    print(f"Cert 1 thresholds L=3..10: {len(c1)} verified")
    print(f"Cert 2 sharpness witnesses: {len(c2)} exact-Q matrices verified")
    print(f"Cert 3 obstructions: 3 unweighted 4x4 + 2 lifted (k=4,5) + subcritical (1/4,1/4) + negative (-1,2)/(2,-1) verified")
    print(f"Cert 4 Desnanot-Jacobi & octahedron identities on spike 5x5: verified")


if __name__ == "__main__":
    main()
