"""
Layer 2b: Automated Parity Audit between paper/main.tex, verify/zero_float_summary.json,
and lean/HigherOrderKV.lean + lean/AuditAxioms.lean.
Checks:
  1. Every threshold and witness constant in paper/main.tex matches verify_zero_float.py digit-for-digit.
  2. Canonical author branding: "Lluis Eriksson" present, zero accented "í" or "\'i".
  3. Zero em-dashes, en-dashes, or double-hyphens ("--", "---", "\u2014", "\u2013") in paper/main.tex.
  4. Zero forbidden Lean claims ("axiom-free", "no axioms", "PosQ").
  5. Every Lean declaration cited in Table 1 exists in lean/HigherOrderKV.lean and is audited in lean/AuditAxioms.lean.
  6. Zero residual R1 UMO patterns in paper/main.tex.
"""

import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tex_path = os.path.join(ROOT, "paper", "main.tex")
sum_path = os.path.join(ROOT, "verify", "zero_float_summary.json")
lean_path = os.path.join(ROOT, "lean", "HigherOrderKV.lean")
audit_path = os.path.join(ROOT, "lean", "AuditAxioms.lean")

tex = open(tex_path, encoding="utf-8").read()
summary = json.load(open(sum_path, encoding="utf-8"))
lean_src = open(lean_path, encoding="utf-8").read()
audit_src = open(audit_path, encoding="utf-8").read()

# 1. Canonical author branding
assert "Lluis Eriksson" in tex, "Canonical author 'Lluis Eriksson' missing"
assert "Lluís" not in tex and "Llu\\'i" not in tex and "Llu\\'{i}" not in tex, "Accented author name found!"

# 2. Zero dashes in prose
for bad in ["--", "\u2014", "\u2013"]:
    assert bad not in tex, f"Forbidden dash/double-hyphen {bad!r} found in paper/main.tex!"

# 3. Forbidden Lean overclaims & stale PosQ references
for bad in ["axiom-free", "axiom free", "no axioms", "zero axioms", "PosQ"]:
    assert bad not in tex, f"Forbidden/stale Lean wording {bad!r} found in paper/main.tex!"
    assert bad.lower() not in tex.lower(), f"Forbidden/stale Lean wording {bad!r} (case-insensitive) found!"
assert "standard axioms subset of" in tex, "Exact Lean axiom clause missing!"

# 4. Zero residual R1 UMO patterns
for bad in [
    "resolve this problem completely",
    "five factors",
    "symmetric Toeplitz",
    "collapses directly to",
    "converse direction",
    "o(\\prod",
    "shifting $\\rho_{3,3}",
]:
    assert bad not in tex, f"Residual R1 pattern {bad!r} found in paper/main.tex!"

# 5. Threshold table digit-for-digit parity
for L_str, vals in summary["cert1_thresholds"].items():
    assert vals["lambda_str"] in tex, f"Threshold lambda_str {vals['lambda_str']} for L={L_str} missing from main.tex"
    assert vals["mu_str"] in tex, f"Threshold mu_str {vals['mu_str']} for L={L_str} missing from main.tex"

# 6. Sharpness witness table digit-for-digit parity
for row in summary["cert2_sharpness"]:
    assert row["min_f2"] in tex, f"Sharpness min_f2 {row['min_f2']} missing from main.tex"
    assert row["min_f1"] in tex, f"Sharpness min_f1 {row['min_f1']} missing from main.tex"

# 7. Obstruction witness table digit-for-digit parity
for row in summary["cert3_obstructions"]["unweighted_4x4"]:
    assert row["min_R2"] in tex, f"Obstruction min_R2 {row['min_R2']} missing from main.tex"
    assert row["min_R2_exact"] in tex, f"Obstruction min_R2_exact {row['min_R2_exact']} missing from main.tex"

# 8. Lean declaration parity (all 17 audited declarations)
of_decls = [
    "cassini_identity",
    "form2_implies_form1",
    "gauge_cancellation",
    "gauge_cancellation_grid",
    "one_minus_inv_gt",
    "base_step_form1",
    "inductive_step_chebyshev",
    "octahedron_gauge_reduction",
    "full_grid_induction",
    "theorem1_algebraic_engine",
]
top_decls = [
    "desnanot_jacobi_3x3",
    "lift_det_2_to_3",
    "det4_neg_of_3x3_minor_gap",
    "obstruction_4x4_lambda100_witness",
    "sharpness_k3_n4_witness",
    "boundary_s_eq_k_nonstrict_witness",
]
for decl in of_decls:
    tex_decl = f"OF.{decl}".replace("_", "\\_")
    assert tex_decl in tex, f"Lean decl OF.{decl} missing from Table 1 in main.tex"
    assert f"theorem {decl}" in lean_src, f"theorem {decl} missing from HigherOrderKV.lean"
    assert f"#print axioms HigherOrderKV.OF.{decl}" in audit_src, f"OF.{decl} not audited in AuditAxioms.lean"

assert "RatQ.instOrderedField" in tex, "RatQ.instOrderedField missing from main.tex"
assert "#print axioms HigherOrderKV.RatQ.instOrderedField" in audit_src, "RatQ.instOrderedField not audited"

for decl in top_decls:
    tex_decl = decl.replace("_", "\\_")
    assert tex_decl in tex, f"Lean decl {decl} missing from Table 1 in main.tex"
    assert f"theorem {decl}" in lean_src, f"theorem {decl} missing from HigherOrderKV.lean"
    assert f"#print axioms HigherOrderKV.{decl}" in audit_src, f"{decl} not audited in AuditAxioms.lean"

print("CONSTANTS_AND_PARITY_ALL_PASS")
