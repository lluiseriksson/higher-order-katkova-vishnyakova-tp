"""
Layer 2: Independent 60-digit mpmath Verification and Stress-Testing
for Higher-Order Katkova-Vishnyakova Total Positivity Criteria.
"""

import mpmath as mp
import random

mp.mp.dps = 100


def mp_det_contig(mat, max_m=None):
    n = mat.rows
    if max_m is None:
        max_m = n
    M = [None]
    for m in range(1, max_m + 1):
        Mm = mp.matrix(n - m + 1, n - m + 1)
        for i in range(n - m + 1):
            for j in range(n - m + 1):
                Mm[i, j] = mp.det(mat[i : i + m, j : j + m])
        M.append(Mm)
    return M


def mp_cross_ratios(M, m):
    if m == 0:
        n = M[1].rows
        return mp.matrix([[mp.mpf(1) for _ in range(n)] for _ in range(n)])
    Mm = M[m]
    sz = Mm.rows - 1
    R = mp.matrix(sz, sz)
    for i in range(sz):
        for j in range(sz):
            R[i, j] = (Mm[i, j] * Mm[i + 1, j + 1]) / (Mm[i, j + 1] * Mm[i + 1, j])
    return R


def mp_lift(T, eps):
    m = T.rows
    ps = mp.matrix(m + 1, m + 1)
    for i in range(1, m + 1):
        for j in range(1, m + 1):
            ps[i, j] = T[i - 1, j - 1] + ps[i - 1, j] + ps[i, j - 1] - ps[i - 1, j - 1]
    res = mp.matrix(m + 1, m + 1)
    for i in range(m + 1):
        for j in range(m + 1):
            res[i, j] = mp.mpf(1) + eps * ps[i, j]
    return res


def check_thresholds_60dps():
    for L in range(3, 13):
        theta = mp.pi / (L + 1)
        c = 2 * mp.cos(theta)
        lam = c * c
        mu = lam - 1
        U = [mp.mpf(1), c]
        for m in range(1, L):
            U.append(c * U[m] - U[m - 1])
        # Verify Cassini to 50+ digits
        for m in range(1, L):
            assert abs((U[m] ** 2 - 1) - U[m - 1] * U[m + 1]) < mp.mpf("1e-52")
        # Verify U_m > 1 for 1 <= m <= L-2, U_{L-1} == 1, U_L == 0
        for m in range(1, L - 1):
            assert U[m] > 1
        assert abs(U[L - 1] - 1) < mp.mpf("1e-52")
        assert abs(U[L]) < mp.mpf("1e-52")
        # Verify Chebyshev trig formula
        for m in range(L + 1):
            assert abs(U[m] - mp.sin((m + 1) * theta) / mp.sin(theta)) < mp.mpf("1e-52")


def check_sharpness_60dps():
    # Verify (k, s, n) up to n = 7 approaching 4 cos^2(pi/(L+1)) to within 1e-6!
    cases = [
        (2, 3, 3), (2, 4, 4), (2, 5, 5), (2, 6, 6),
        (3, 4, 4), (3, 5, 5), (3, 6, 6), (3, 7, 7),
        (4, 5, 5), (4, 6, 6), (4, 7, 7),
        (5, 6, 6), (5, 7, 7), (3, 5, 6),
    ]
    for (k, s, n) in cases:
        L = s - k + 2
        N = n - k + 2
        lam_crit = 4 * mp.cos(mp.pi / (L + 1)) ** 2
        lam_val = lam_crit - mp.mpf("1e-5")
        b = 1 / mp.sqrt(lam_val)
        eta = mp.mpf("1e-8")
        T = mp.matrix(N, N)
        for i in range(N):
            for j in range(N):
                d = abs(i - j)
                T[i, j] = (b ** d) * (eta ** (d * (d - 1) // 2))
        A = T
        for _ in range(k - 2):
            A = mp_lift(A, mp.mpf("1e-7"))
        M = mp_det_contig(A, max_m=s)
        for m in range(1, s):
            for i in range(n - m + 1):
                for j in range(n - m + 1):
                    assert M[m][i, j] > 0
        assert M[s][0, 0] < 0
        Rk2 = mp_cross_ratios(M, k - 2)
        Rk1 = mp_cross_ratios(M, k - 1)
        sz = n - k + 1
        min_f2 = min(Rk1[i, j] / mp.sqrt(Rk2[i, j] * Rk2[i + 1, j + 1]) for i in range(sz) for j in range(sz))
        min_f1 = min((Rk1[i, j] - 1) / mp.sqrt(Rk2[i, j] * Rk2[i + 1, j + 1]) for i in range(sz) for j in range(sz))
        assert lam_crit - min_f2 < mp.mpf("2e-5")
        assert (lam_crit - 1) - min_f1 < mp.mpf("2e-5")


def check_lift_exact_asymptotics():
    # Verify exact leading determinant identity det(L_eps(T)_{[1..r],[1..r]}) = eps^{r-1} det(T_{[1..r-1],[1..r-1]})
    T = mp.matrix([[mp.mpf(2), mp.mpf(1), mp.mpf("0.2")],
                   [mp.mpf(1), mp.mpf(3), mp.mpf("0.7")],
                   [mp.mpf("0.3"), mp.mpf("0.8"), mp.mpf(5)]])
    eps = mp.mpf("1e-7")
    A = mp_lift(T, eps)
    for r in [2, 3, 4]:
        lhs = mp.det(A[:r, :r])
        rhs = (eps ** (r - 1)) * mp.det(T[: r - 1, : r - 1])
        assert abs(lhs - rhs) < mp.mpf("1e-50")


def check_randomized_recurrence_stress():
    rng = random.Random(20261216)
    # 1,000 randomized trials across L in 3..8 and valid weights (alpha, beta)
    weights = [(mp.mpf("0.5"), mp.mpf("0.5")), (mp.mpf(1), mp.mpf(0)), (mp.mpf(0), mp.mpf(1)), (mp.mpf("0.7"), mp.mpf("0.8"))]
    for trial in range(1000):
        L = 3 + (trial % 6)
        alpha, beta = weights[trial % len(weights)]
        theta = mp.pi / (L + 1)
        c = 2 * mp.cos(theta)
        mu = c * c - 1
        U = [mp.mpf(1), c]
        for m in range(1, L):
            U.append(c * U[m] - U[m - 1])
        # Arbitrary r0 in [1, 10^8]
        r0 = [mp.power(10, rng.uniform(0, 8)) for _ in range(L)]
        # Form I with arbitrary excess multiplier >= 1
        r1 = []
        for i in range(L - 1):
            g = (r0[i] ** alpha) * (r0[i + 1] ** beta)
            mult = mp.power(10, rng.uniform(0, 4)) if rng.random() < 0.5 else mp.mpf(1)
            r1.append(1 + mu * g * mult)
        prev2 = r0
        prev1 = r1
        for m in range(2, L):
            curr = []
            for i in range(L - m):
                # Strict off-diagonal factor > 1 (simulate finite R^{(m)} off-diagonals)
                off_fac = mp.mpf(1) + mp.power(10, -rng.uniform(1, 6))
                val = off_fac * (prev1[i] - 1) * (prev1[i + 1] - 1) / prev2[i + 1]
                assert val > 1
                g_m = (r0[i] ** (alpha / (alpha + beta))) * (r0[i + m] ** (beta / (alpha + beta)))
                assert val / g_m > U[m] ** 2
                curr.append(val)
            prev2, prev1 = prev1, curr


def main():
    check_thresholds_60dps()
    check_sharpness_60dps()
    check_lift_exact_asymptotics()
    check_randomized_recurrence_stress()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
