"""
Layer 3: pytest -W error Suite with AST (0,0,0) Enforcement and Adversarial Negative Controls.
"""

import ast
from fractions import Fraction
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float():
    """Enforce AST (0, 0, 0) on verify/verify_zero_float.py: zero float literals, zero float() calls, zero float imports."""
    path = os.path.join(ROOT, "verify", "verify_zero_float.py")
    with open(path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)

    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "numpy", "scipy", "mpmath", "cmath", "statistics", "decimal"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1

    assert (float_literals, float_calls, float_imports) == (0, 0, 0)


def test_cert1_chebyshev_and_thresholds():
    thresholds = vzf.verify_chebyshev_and_thresholds()
    assert len(thresholds) == 8
    assert thresholds[3]["lambda_str"].startswith("2.000000000")
    assert thresholds[5]["lambda_str"].startswith("3.000000000")


def test_cert2_sharpness_all_cases():
    res = vzf.verify_sharpness_witnesses()
    assert len(res) == 10


def test_cert3_obstructions():
    out = vzf.verify_obstructions()
    assert len(out["unweighted_4x4"]) == 3
    assert out["subcritical_quarter_quarter"]["det_A_neg"] is True
    assert out["negative_exponents"]["alpha_neg1_beta_2_det_neg"] is True
    assert out["negative_exponents"]["alpha_2_beta_neg1_det_neg"] is True


def test_cert4_sufficiency_and_identities():
    out = vzf.verify_sufficiency_and_desnanot()
    assert out["desnanot_jacobi_exact_5x5"] is True
    assert out["octahedron_recurrence_exact_5x5"] is True
    assert out["spike_tp5_certified"] is True


def test_negative_control_below_threshold_fails_tp():
    """Adversarial negative control: slightly below lambda_*(4,3) = 2 produces det(A) < 0."""
    b = Fraction(71, 100)  # 1/b^2 = 10000/5041 < 2
    t3 = vzf.build_toeplitz_base_q(3, b, Fraction(1, 1000))
    a4 = vzf.lift_q(t3, Fraction(1, 10 ** 6))
    m4 = vzf.contig_minors_q(a4)
    assert all(m4[m][i][j] > 0 for m in [1, 2, 3] for i in range(5 - m) for j in range(5 - m))
    assert m4[4][0][0] < 0


def test_negative_control_above_threshold_forces_tp():
    """Positive mirror of negative control: at b = 7/10 (1/b^2 = 100/49 > 2), the same lifted construction is strictly TP."""
    b = Fraction(7, 10)  # 1/b^2 = 100/49 > 2
    t3 = vzf.build_toeplitz_base_q(3, b, Fraction(1, 1000))
    a4 = vzf.lift_q(t3, Fraction(1, 10 ** 6))
    m4 = vzf.contig_minors_q(a4)
    assert all(m4[m][i][j] > 0 for m in [1, 2, 3, 4] for i in range(5 - m) for j in range(5 - m))


def test_negative_control_boundary_s_equals_k_nonstrict_fails():
    """Adversarial negative control at s = k: non-strict R^{(k-1)}_{1,1} - 1 = 0 gives det(A) = 0 (not strictly TP_k)."""
    # 3x3 strictly TP_2 matrix with R^{(2)}_{1,1} = 1 => det(A) = 0!
    # R^{(2)}_{1,1} = (R1[0][0]-1)(R1[1][1]-1) / ((1 - 1/R1[0][1])*(1 - 1/R1[1][0])) = 1
    # Set R1 = [[3/2, 2], [2, 3/2]]: (1/2)*(1/2) / ((1/2)*(1/2)) = 1 => det(A) = 0!
    r1 = [[Fraction(3, 2), Fraction(2, 1)], [Fraction(2, 1), Fraction(3, 2)]]
    a3 = vzf.matrix_from_r1_q(r1)
    m3 = vzf.contig_minors_q(a3)
    assert all(m3[m][i][j] > 0 for m in [1, 2] for i in range(4 - m) for j in range(4 - m))
    assert m3[3][0][0] == 0


def test_negative_control_dodgson_tp_does_not_imply_tp():
    """Adversarial negative control: Dodgson matrix M^{(2)}(A) can be strictly TP with all 2x2 cross-ratios > 1000 while det(A) < 0."""
    a4 = vzf.build_unweighted_obstruction_4x4(4000000, 10000, 10000)
    m4 = vzf.contig_minors_q(a4)
    assert vzf.det_q(m4[2]) > 0
    r2 = vzf.cross_ratios_q(m4, 2)
    assert min(r2[i][j] for i in range(2) for j in range(2)) > Fraction(1000)
    assert m4[4][0][0] < 0


def test_negative_control_lift_exact_det_scaling():
    """Verify det(L_eps(T)_{[1..r],[1..r]}) = eps^{r-1} det(T_{[1..r-1],[1..r-1]}) identically over Q."""
    t = [
        [Fraction(3), Fraction(1), Fraction(1, 5)],
        [Fraction(2), Fraction(5), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(2, 3), Fraction(7)],
    ]
    eps = Fraction(1, 13)
    a = vzf.lift_q(t, eps)
    for r in [2, 3, 4]:
        lhs = vzf.det_q([row[:r] for row in a[:r]])
        rhs = (eps ** (r - 1)) * vzf.det_q([row[: r - 1] for row in t[: r - 1]])
        assert lhs == rhs
