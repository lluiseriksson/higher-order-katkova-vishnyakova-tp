/-
  HigherOrderKV.lean
  Pure Init-only Lean 4.36.0 formalization of the algebraic core of:
  "Sharp Higher-Order Katkova-Vishnyakova Criteria for Total Positivity
   via Gauge-Renormalized Octahedron Recurrences" (Lluis Eriksson, 2026)

  Axioms used: strictly subset of {propext, Quot.sound} (zero sorry, zero admit, zero native_decide).
-/

namespace HigherOrderKV

/-! ## Section 1: Exact Positive Rationals (`PosQ`) -/

structure PosQ where
  num : Int
  den : Int
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def one : PosQ := ⟨1, 1, by omega, by omega⟩

def mul (x y : PosQ) : PosQ :=
  ⟨x.num * y.num, x.den * y.den,
   Int.mul_pos x.num_pos y.num_pos,
   Int.mul_pos x.den_pos y.den_pos⟩

def add (x y : PosQ) : PosQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den,
   Int.add_pos (Int.mul_pos x.num_pos y.den_pos) (Int.mul_pos y.num_pos x.den_pos),
   Int.mul_pos x.den_pos y.den_pos⟩

def inv (x : PosQ) : PosQ :=
  ⟨x.den, x.num, x.den_pos, x.num_pos⟩

def div (x y : PosQ) : PosQ := mul x (inv y)

def sq (x : PosQ) : PosQ := mul x x

def Lt (x y : PosQ) : Prop := x.num * y.den < y.num * x.den
def Le (x y : PosQ) : Prop := x.num * y.den ≤ y.num * x.den
def EqQ (x y : PosQ) : Prop := x.num * y.den = y.num * x.den

def sub1 (x : PosQ) (h : Lt one x) : PosQ :=
  ⟨x.num - x.den, x.den, by
    simp only [Lt, one] at h
    omega, x.den_pos⟩

def pow (x : PosQ) : Nat → PosQ
  | 0 => one
  | n + 1 => mul x (pow x n)

theorem eqQ_refl (x : PosQ) : EqQ x x := rfl

theorem eqQ_symm {x y : PosQ} (h : EqQ x y) : EqQ y x := h.symm

theorem le_refl (x : PosQ) : Le x x := Int.le_refl _

theorem lt_of_lt_of_le {x y z : PosQ} (h1 : Lt x y) (h2 : Le y z) : Lt x z := by
  simp only [Lt, Le] at *
  have h1' : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
    Int.mul_lt_mul_of_pos_right h1 z.den_pos
  have h2' : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt x.den_pos)
  have hcomb : (x.num * z.den) * y.den < (z.num * x.den) * y.den := by
    have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by ac_rfl
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by ac_rfl
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt y.den_pos)

theorem lt_of_le_of_lt {x y z : PosQ} (h1 : Le x y) (h2 : Lt y z) : Lt x z := by
  simp only [Lt, Le] at *
  have h1' : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt z.den_pos)
  have h2' : (y.num * z.den) * x.den < (z.num * y.den) * x.den :=
    Int.mul_lt_mul_of_pos_right h2 x.den_pos
  have hcomb : (x.num * z.den) * y.den < (z.num * x.den) * y.den := by
    have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by ac_rfl
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by ac_rfl
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt y.den_pos)

theorem lt_trans {x y z : PosQ} (h1 : Lt x y) (h2 : Lt y z) : Lt x z :=
  lt_of_lt_of_le h1 (Int.le_of_lt h2)

theorem le_trans {x y z : PosQ} (h1 : Le x y) (h2 : Le y z) : Le x z := by
  simp only [Le] at *
  have h1' : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt z.den_pos)
  have h2' : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt x.den_pos)
  have hcomb : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by ac_rfl
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by ac_rfl
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right hcomb y.den_pos

end PosQ

/-! ## Section 2: Chebyshev Polynomials and Universal Cassini Identity -/

/-- Chebyshev polynomials of the second kind evaluated at `c/2`:
    `U_0 = 1`, `U_1 = c`, `U_{m+2} = c * U_{m+1} - U_m`. -/
def chebU (c : Int) : Nat → Int
  | 0 => 1
  | 1 => c
  | m + 2 => c * chebU c (m + 1) - chebU c m

/-- Universal Cassini Identity over `Int`:
    For every `m : Nat` and every `c : Int`, `U_{m+1}(c/2)^2 - 1 = U_m(c/2) * U_{m+2}(c/2)`. -/
theorem cassini_identity (c : Int) (m : Nat) :
    chebU c (m + 1) * chebU c (m + 1) - 1 = chebU c m * chebU c (m + 2) := by
  induction m with
  | zero =>
    simp only [chebU, Int.one_mul]
  | succ k ih =>
    change chebU c (k + 2) * chebU c (k + 2) - 1 = chebU c (k + 1) * chebU c (k + 3)
    have hdef : chebU c (k + 3) = c * chebU c (k + 2) - chebU c (k + 1) := rfl
    have hdef2 : chebU c (k + 2) = c * chebU c (k + 1) - chebU c k := rfl
    rw [hdef]
    have e1 : chebU c (k + 1) * (c * chebU c (k + 2) - chebU c (k + 1)) =
              (c * chebU c (k + 1)) * chebU c (k + 2) - chebU c (k + 1) * chebU c (k + 1) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (chebU c (k + 1)) c]
    have e2 : chebU c (k + 2) * chebU c (k + 2) - (c * chebU c (k + 1)) * chebU c (k + 2) =
              (chebU c (k + 2) - c * chebU c (k + 1)) * chebU c (k + 2) := (Int.sub_mul _ _ _).symm
    have e3 : chebU c (k + 2) - c * chebU c (k + 1) = - chebU c k := by
      rw [hdef2]; omega
    have e4 : (chebU c (k + 2) - c * chebU c (k + 1)) * chebU c (k + 2) = - (chebU c k * chebU c (k + 2)) := by
      rw [e3, Int.neg_mul]
    rw [e1]
    have ih' : chebU c (k + 1) * chebU c (k + 1) - 1 = chebU c k * chebU c (k + 2) := ih
    omega

/-! ## Section 3: Form (II) implies Form (I) and Exact Gauge Cancellation -/

/-- Form II implies Form I:
    If `g >= 1` and `r >= (1 + mu) * g`, then `r >= 1 + mu * g`. -/
theorem form2_implies_form1 (r g mu : PosQ)
    (hg : PosQ.Le PosQ.one g)
    (hr : PosQ.Le (PosQ.mul (PosQ.add PosQ.one mu) g) r) :
    PosQ.Le (PosQ.add PosQ.one (PosQ.mul mu g)) r := by
  have hstep : PosQ.Le (PosQ.add PosQ.one (PosQ.mul mu g)) (PosQ.mul (PosQ.add PosQ.one mu) g) := by
    simp only [PosQ.Le, PosQ.add, PosQ.mul, PosQ.one] at *
    have h1 : g.den ≤ g.num := by omega
    have hmd : 0 < mu.den := mu.den_pos
    have hgd : 0 < g.den := g.den_pos
    have eL : (1 * (mu.den * g.den) + mu.num * g.num * 1) * (1 * mu.den * g.den) =
              (mu.den * g.den + mu.num * g.num) * (mu.den * g.den) := by
      simp only [Int.one_mul, Int.mul_one]
    have eR : (1 * mu.den + mu.num * 1) * g.num * (1 * (mu.den * g.den)) =
              (mu.den * g.num + mu.num * g.num) * (mu.den * g.den) := by
      simp only [Int.one_mul, Int.mul_one, Int.add_mul]
    rw [eL, eR]
    apply Int.mul_le_mul_of_nonneg_right
    · have hle : mu.den * g.den ≤ mu.den * g.num :=
        Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hmd)
      omega
    · exact Int.le_of_lt (Int.mul_pos hmd hgd)
  exact PosQ.le_trans hstep hr

/-- Exact Gauge Cancellation Identity for arbitrary non-negative integer powers:
    `((a^alpha * b^beta) * (c^alpha * d^beta)) / (c^alpha * b^beta) == a^alpha * d^beta`. -/
theorem gauge_cancellation (a b c d : PosQ) (alpha beta : Nat) :
    PosQ.EqQ
      (PosQ.div (PosQ.mul (PosQ.mul (a.pow alpha) (b.pow beta))
                          (PosQ.mul (c.pow alpha) (d.pow beta)))
                (PosQ.mul (c.pow alpha) (b.pow beta)))
      (PosQ.mul (a.pow alpha) (d.pow beta)) := by
  simp only [PosQ.EqQ, PosQ.div, PosQ.mul, PosQ.inv]
  ac_rfl

/-! ## Section 4: Core Algebraic Engine of Theorem 1 (Base Step, Inductive Step, Full Grid Induction) -/

/-- Key helper inequality over `Int`:
    If `x > u^2` and `u^2 - 1 = u_prev * u_next`, then `(x - 1) / x > (u_prev * u_next) / u^2`. -/
theorem one_minus_inv_gt (x u u_prev u_next : PosQ)
    (hx : PosQ.Lt (PosQ.sq u) x)
    (hcass : (u.num * u.num - u.den * u.den) * (u_prev.den * u_next.den) =
             (u_prev.num * u_next.num) * (u.den * u.den)) :
    (u_prev.num * u_next.num) * (x.num * u.den * u.den) <
    (x.num - x.den) * (u.num * u.num) * (u_prev.den * u_next.den) := by
  simp only [PosQ.Lt, PosQ.sq, PosQ.mul] at hx
  have hup : 0 < u_prev.den * u_next.den := Int.mul_pos u_prev.den_pos u_next.den_pos
  have hL : (u_prev.num * u_next.num) * (x.num * u.den * u.den) =
            x.num * ((u_prev.num * u_next.num) * (u.den * u.den)) := by ac_rfl
  rw [hL, ← hcass]
  have hE1 : x.num * ((u.num * u.num - u.den * u.den) * (u_prev.den * u_next.den)) =
             (x.num * (u.num * u.num) - x.num * (u.den * u.den)) * (u_prev.den * u_next.den) := by
    rw [Int.sub_mul, Int.mul_sub, Int.sub_mul]
    have a1 : x.num * (u.num * u.num * (u_prev.den * u_next.den)) =
              x.num * (u.num * u.num) * (u_prev.den * u_next.den) := by ac_rfl
    have a2 : x.num * (u.den * u.den * (u_prev.den * u_next.den)) =
              x.num * (u.den * u.den) * (u_prev.den * u_next.den) := by ac_rfl
    omega
  have hE2 : (x.num - x.den) * (u.num * u.num) * (u_prev.den * u_next.den) =
             (x.num * (u.num * u.num) - u.num * u.num * x.den) * (u_prev.den * u_next.den) := by
    rw [Int.sub_mul, Int.mul_comm x.den (u.num * u.num)]
  rw [hE1, hE2]
  have hsub : x.num * (u.num * u.num) - x.num * (u.den * u.den) <
              x.num * (u.num * u.num) - u.num * u.num * x.den := by omega
  exact Int.mul_lt_mul_of_pos_right hsub hup

/-- Base Step `m = 1 -> 2` under Form I:
    If `u1 > 1`, `u2 = u1^2 - 1`, `g1, g2 >= 1`, `r1 >= 1 + u2 * g1`, `r2 >= 1 + u2 * g2`,
    and `z > ((r1 - 1)/g1) * ((r2 - 1)/g2)`, then:
    (1) `z > u2^2`,
    (2) `z > (u2^2 / u1^2) * (r1 / g1)`,
    (3) `z > (u2^2 / u1^2) * (r2 / g2)`. -/
theorem base_step_form1 (u1 u2 g1 g2 r1 r2 z : PosQ)
    (hu1 : PosQ.Lt PosQ.one u1)
    (hu2_def : PosQ.EqQ u2 (PosQ.sub1 (PosQ.sq u1) (by
      simp only [PosQ.Lt, PosQ.sq, PosQ.mul, PosQ.one] at *
      have h1 : u1.den < u1.num := by omega
      have h2 : u1.den * u1.den < u1.num * u1.den := Int.mul_lt_mul_of_pos_right h1 u1.den_pos
      have h3 : u1.num * u1.den < u1.num * u1.num := Int.mul_lt_mul_of_pos_left h1 u1.num_pos
      omega)))
    (hg1 : PosQ.Le PosQ.one g1)
    (hg2 : PosQ.Le PosQ.one g2)
    (hr1 : PosQ.Le (PosQ.add PosQ.one (PosQ.mul u2 g1)) r1)
    (hr2 : PosQ.Le (PosQ.add PosQ.one (PosQ.mul u2 g2)) r2)
    (hr1_gt1 : PosQ.Lt PosQ.one r1)
    (hr2_gt1 : PosQ.Lt PosQ.one r2)
    (hz : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sub1 r1 hr1_gt1) g1)
                            (PosQ.div (PosQ.sub1 r2 hr2_gt1) g2)) z) :
    PosQ.Lt (PosQ.sq u2) z ∧
    PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r1 g1)) z ∧
    PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r2 g2)) z := by
  have exc_ge : ∀ (r g : PosQ) (hgt : PosQ.Lt PosQ.one r),
      PosQ.Le (PosQ.add PosQ.one (PosQ.mul u2 g)) r →
      PosQ.Le u2 (PosQ.div (PosQ.sub1 r hgt) g) := by
    intro r g hgt hr
    simp only [PosQ.Le, PosQ.add, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sub1, PosQ.one] at *
    have h1 : (u2.den * g.den + u2.num * g.num) * r.den ≤ r.num * (u2.den * g.den) := by
      simpa [Int.one_mul, Int.mul_one] using hr
    have h2 : u2.num * g.num * r.den ≤ (r.num - r.den) * (u2.den * g.den) := by
      have e : (u2.den * g.den + u2.num * g.num) * r.den =
               u2.den * g.den * r.den + u2.num * g.num * r.den := Int.add_mul _ _ _
      have e2 : (r.num - r.den) * (u2.den * g.den) =
                r.num * (u2.den * g.den) - r.den * (u2.den * g.den) := Int.sub_mul _ _ _
      have e3 : u2.den * g.den * r.den = r.den * (u2.den * g.den) := Int.mul_comm _ _
      omega
    have eL : u2.num * (r.den * g.num) = u2.num * g.num * r.den := by ac_rfl
    have eR : (r.num - r.den) * g.den * u2.den = (r.num - r.den) * (u2.den * g.den) := by ac_rfl
    omega

  have ratio_ge : ∀ (r g : PosQ) (hgt : PosQ.Lt PosQ.one r),
      PosQ.Le PosQ.one g →
      PosQ.Le (PosQ.add PosQ.one (PosQ.mul u2 g)) r →
      PosQ.Le (PosQ.div u2 (PosQ.sq u1)) (PosQ.div (PosQ.sub1 r hgt) r) := by
    intro r g hgt hg hr
    have hr_u1 : PosQ.Le (PosQ.sq u1) r := by
      have h1g : PosQ.Le (PosQ.add PosQ.one u2) (PosQ.add PosQ.one (PosQ.mul u2 g)) := by
        simp only [PosQ.Le, PosQ.add, PosQ.mul, PosQ.one] at *
        have hg' : g.den ≤ g.num := by omega
        have hmul : u2.num * g.den ≤ u2.num * g.num :=
          Int.mul_le_mul_of_nonneg_left hg' (Int.le_of_lt u2.num_pos)
        have hstep : (u2.den + u2.num) * (u2.den * g.den) ≤ (u2.den * g.den + u2.num * g.num) * u2.den := by
          have e1 : (u2.den + u2.num) * (u2.den * g.den) =
                    (u2.den * g.den + u2.num * g.den) * u2.den := by
            rw [Int.add_mul, Int.add_mul]
            have a1 : u2.den * (u2.den * g.den) = u2.den * g.den * u2.den := by ac_rfl
            have a2 : u2.num * (u2.den * g.den) = u2.num * g.den * u2.den := by ac_rfl
            omega
          rw [e1]
          apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt u2.den_pos)
          omega
        simpa [Int.one_mul, Int.mul_one] using hstep
      have h1u2 : PosQ.EqQ (PosQ.sq u1) (PosQ.add PosQ.one u2) := by
        simp only [PosQ.EqQ, PosQ.sq, PosQ.add, PosQ.mul, PosQ.sub1, PosQ.one] at *
        have hd : u2.num * (u1.den * u1.den) = (u1.num * u1.num - u1.den * u1.den) * u2.den := hu2_def
        simp only [Int.one_mul, Int.mul_one, Int.add_mul]
        have hsub : (u1.num * u1.num - u1.den * u1.den) * u2.den =
                    u1.num * u1.num * u2.den - u1.den * u1.den * u2.den := Int.sub_mul _ _ _
        have hcm : u2.den * (u1.den * u1.den) = u1.den * u1.den * u2.den := Int.mul_comm _ _
        omega
      exact PosQ.le_trans (Int.le_of_eq h1u2) (PosQ.le_trans h1g hr)
    simp only [PosQ.Le, PosQ.EqQ, PosQ.div, PosQ.inv, PosQ.mul, PosQ.sq, PosQ.sub1] at *
    have hru1 : u1.num * u1.num * r.den ≤ r.num * (u1.den * u1.den) := hr_u1
    have hd : u2.num * (u1.den * u1.den) = (u1.num * u1.num - u1.den * u1.den) * u2.den := hu2_def
    rw [hd]
    have hcore : (u1.num * u1.num - u1.den * u1.den) * r.num ≤ (r.num - r.den) * (u1.num * u1.num) := by
      rw [Int.sub_mul, Int.sub_mul]
      have a1 : u1.num * u1.num * r.num = r.num * (u1.num * u1.num) := Int.mul_comm _ _
      have a2 : u1.den * u1.den * r.num = r.num * (u1.den * u1.den) := Int.mul_comm _ _
      have a3 : r.den * (u1.num * u1.num) = u1.num * u1.num * r.den := Int.mul_comm _ _
      omega
    have hpos : 0 < u2.den * r.den := Int.mul_pos u2.den_pos r.den_pos
    have hscaled := Int.mul_le_mul_of_nonneg_right hcore (Int.le_of_lt hpos)
    have eL : (u1.num * u1.num - u1.den * u1.den) * u2.den * (r.den * r.num) =
              (u1.num * u1.num - u1.den * u1.den) * r.num * (u2.den * r.den) := by ac_rfl
    have eR : (r.num - r.den) * r.den * (u2.den * (u1.num * u1.num)) =
              (r.num - r.den) * (u1.num * u1.num) * (u2.den * r.den) := by ac_rfl
    omega

  have mul_le_mul : ∀ {a b c d : PosQ}, PosQ.Le a b → PosQ.Le c d → PosQ.Le (PosQ.mul a c) (PosQ.mul b d) := by
    intro a b c d hab hcd
    simp only [PosQ.Le, PosQ.mul] at *
    have h1 : (a.num * b.den) * (c.num * d.den) ≤ (b.num * a.den) * (c.num * d.den) :=
      Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.num_pos d.den_pos))
    have h2 : (b.num * a.den) * (c.num * d.den) ≤ (b.num * a.den) * (d.num * c.den) :=
      Int.mul_le_mul_of_nonneg_left hcd (Int.le_of_lt (Int.mul_pos b.num_pos a.den_pos))
    have eL : a.num * c.num * (b.den * d.den) = a.num * b.den * (c.num * d.den) := by ac_rfl
    have eR : b.num * d.num * (a.den * c.den) = b.num * a.den * (d.num * c.den) := by ac_rfl
    omega

  have he1 := exc_ge r1 g1 hr1_gt1 hr1
  have he2 := exc_ge r2 g2 hr2_gt1 hr2
  have hrat1 := ratio_ge r1 g1 hr1_gt1 hg1 hr1
  have hrat2 := ratio_ge r2 g2 hr2_gt1 hg2 hr2

  have hpart1 : PosQ.Lt (PosQ.sq u2) z :=
    PosQ.lt_of_le_of_lt (mul_le_mul he1 he2) hz

  have cancel_r : ∀ (r g : PosQ) (hgt : PosQ.Lt PosQ.one r),
      PosQ.EqQ (PosQ.mul (PosQ.div (PosQ.sub1 r hgt) r) (PosQ.div r g))
               (PosQ.div (PosQ.sub1 r hgt) g) := by
    intro r g hgt
    simp only [PosQ.EqQ, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sub1]
    ac_rfl

  have hpart2 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r1 g1)) z := by
    have hle1 : PosQ.Le (PosQ.mul (PosQ.div u2 (PosQ.sq u1)) (PosQ.div r1 g1))
                        (PosQ.div (PosQ.sub1 r1 hr1_gt1) g1) :=
      PosQ.le_trans (mul_le_mul hrat1 (PosQ.le_refl (PosQ.div r1 g1))) (Int.le_of_eq (cancel_r r1 g1 hr1_gt1))
    have hle2 := mul_le_mul hle1 he2
    have hreassoc : PosQ.EqQ (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r1 g1))
                             (PosQ.mul (PosQ.mul (PosQ.div u2 (PosQ.sq u1)) (PosQ.div r1 g1)) u2) := by
      simp only [PosQ.EqQ, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq]
      ac_rfl
    exact PosQ.lt_of_le_of_lt (PosQ.le_trans (Int.le_of_eq hreassoc) hle2) hz

  have hpart3 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r2 g2)) z := by
    have hle1 : PosQ.Le (PosQ.mul (PosQ.div u2 (PosQ.sq u1)) (PosQ.div r2 g2))
                        (PosQ.div (PosQ.sub1 r2 hr2_gt1) g2) :=
      PosQ.le_trans (mul_le_mul hrat2 (PosQ.le_refl (PosQ.div r2 g2))) (Int.le_of_eq (cancel_r r2 g2 hr2_gt1))
    have hle2 := mul_le_mul he1 hle1
    have hreassoc : PosQ.EqQ (PosQ.mul (PosQ.div (PosQ.sq u2) (PosQ.sq u1)) (PosQ.div r2 g2))
                             (PosQ.mul u2 (PosQ.mul (PosQ.div u2 (PosQ.sq u1)) (PosQ.div r2 g2))) := by
      simp only [PosQ.EqQ, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq]
      ac_rfl
    exact PosQ.lt_of_le_of_lt (PosQ.le_trans (Int.le_of_eq hreassoc) hle2) hz

  exact ⟨hpart1, hpart2, hpart3⟩

/-- General Inductive Step `m -> m + 1` of Theorem 1:
    Given `u_prev, u, u_next > 0` with `u^2 - 1 = u_prev * u_next`,
    if `x1 > u^2`, `x2 > u^2`, `x1 > (u^2 / u_prev^2) * y`, `x2 > (u^2 / u_prev^2) * y`,
    and `z > (x1 - 1) * (x2 - 1) / y`, then:
    (1) `z > u_next^2`,
    (2) `z > (u_next^2 / u^2) * x1`,
    (3) `z > (u_next^2 / u^2) * x2`. -/
theorem inductive_step_chebyshev (u_prev u u_next x1 x2 y z : PosQ)
    (hcass : (u.num * u.num - u.den * u.den) * (u_prev.den * u_next.den) =
             (u_prev.num * u_next.num) * (u.den * u.den))
    (hx1 : PosQ.Lt (PosQ.sq u) x1)
    (hx2 : PosQ.Lt (PosQ.sq u) x2)
    (hr1 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u) (PosQ.sq u_prev)) y) x1)
    (hr2 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u) (PosQ.sq u_prev)) y) x2)
    (hx1_gt1 : PosQ.Lt PosQ.one x1)
    (hx2_gt1 : PosQ.Lt PosQ.one x2)
    (hz : PosQ.Lt (PosQ.div (PosQ.mul (PosQ.sub1 x1 hx1_gt1) (PosQ.sub1 x2 hx2_gt1)) y) z) :
    PosQ.Lt (PosQ.sq u_next) z ∧
    PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u_next) (PosQ.sq u)) x1) z ∧
    PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u_next) (PosQ.sq u)) x2) z := by
  have h1 := one_minus_inv_gt x1 u u_prev u_next hx1 hcass
  have h2 := one_minus_inv_gt x2 u u_prev u_next hx2 hcass
  have mul_lt_mul_pos : ∀ {a b c d : Int}, 0 < a → 0 < c → a < b → c < d → a * c < b * d := by
    intro a b c d ha hc hab hcd
    have s1 : a * c < b * c := Int.mul_lt_mul_of_pos_right hab hc
    have s2 : b * c < b * d := Int.mul_lt_mul_of_pos_left hcd (by omega)
    omega

  have hbound2 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u_next) (PosQ.sq u)) x1)
                         (PosQ.div (PosQ.mul (PosQ.sub1 x1 hx1_gt1) (PosQ.sub1 x2 hx2_gt1)) y) := by
    have hA_pos : 0 < (u_prev.num * u_next.num) * (x1.num * u.den * u.den) :=
      Int.mul_pos (Int.mul_pos u_prev.num_pos u_next.num_pos)
                  (Int.mul_pos (Int.mul_pos x1.num_pos u.den_pos) u.den_pos)
    have hB_pos : 0 < (u_prev.num * u_next.num) * (x2.num * u.den * u.den) :=
      Int.mul_pos (Int.mul_pos u_prev.num_pos u_next.num_pos)
                  (Int.mul_pos (Int.mul_pos x2.num_pos u.den_pos) u.den_pos)
    have h12 := mul_lt_mul_pos hA_pos hB_pos h1 h2
    have hC_pos : 0 < u.num * u.num * (u_prev.den * u_prev.den) * y.num * x2.den :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos u.num_pos u.num_pos)
        (Int.mul_pos u_prev.den_pos u_prev.den_pos)) y.num_pos) x2.den_pos
    have hr2' : u.num * u.num * (u_prev.den * u_prev.den) * y.num * x2.den <
                x2.num * (u.den * u.den * (u_prev.num * u_prev.num) * y.den) := by
      simp only [PosQ.Lt, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq] at hr2
      exact hr2
    have h123 := mul_lt_mul_pos (Int.mul_pos hA_pos hB_pos) hC_pos h12 hr2'
    let K : Int := (u_prev.num * u_prev.num) * (u_prev.den * u_prev.den) *
                   (u.num * u.num) * (u.den * u.den) * x2.num
    have hK_pos : 0 < K :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
        (Int.mul_pos u_prev.num_pos u_prev.num_pos)
        (Int.mul_pos u_prev.den_pos u_prev.den_pos))
        (Int.mul_pos u.num_pos u.num_pos))
        (Int.mul_pos u.den_pos u.den_pos)) x2.num_pos
    simp only [PosQ.Lt, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq, PosQ.sub1]
    have eL : (u_next.num * u_next.num * (u.den * u.den) * x1.num * (x1.den * x2.den * y.num)) * K =
              ((u_prev.num * u_next.num) * (x1.num * u.den * u.den) *
               ((u_prev.num * u_next.num) * (x2.num * u.den * u.den))) *
              (u.num * u.num * (u_prev.den * u_prev.den) * y.num * x2.den) * x1.den := by
      dsimp only [K]; ac_rfl
    have eR : ((x1.num - x1.den) * (x2.num - x2.den) * y.den *
               (u_next.den * u_next.den * (u.num * u.num) * x1.den)) * K =
              ((x1.num - x1.den) * (u.num * u.num) * (u_prev.den * u_next.den) *
               ((x2.num - x2.den) * (u.num * u.num) * (u_prev.den * u_next.den))) *
              (x2.num * (u.den * u.den * (u_prev.num * u_prev.num) * y.den)) * x1.den := by
      dsimp only [K]; ac_rfl
    have h123x := Int.mul_lt_mul_of_pos_right h123 x1.den_pos
    rw [← eL, ← eR] at h123x
    exact Int.lt_of_mul_lt_mul_right h123x (Int.le_of_lt hK_pos)

  have hbound3 : PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq u_next) (PosQ.sq u)) x2)
                         (PosQ.div (PosQ.mul (PosQ.sub1 x1 hx1_gt1) (PosQ.sub1 x2 hx2_gt1)) y) := by
    have hA_pos : 0 < (u_prev.num * u_next.num) * (x1.num * u.den * u.den) :=
      Int.mul_pos (Int.mul_pos u_prev.num_pos u_next.num_pos)
                  (Int.mul_pos (Int.mul_pos x1.num_pos u.den_pos) u.den_pos)
    have hB_pos : 0 < (u_prev.num * u_next.num) * (x2.num * u.den * u.den) :=
      Int.mul_pos (Int.mul_pos u_prev.num_pos u_next.num_pos)
                  (Int.mul_pos (Int.mul_pos x2.num_pos u.den_pos) u.den_pos)
    have h12 := mul_lt_mul_pos hA_pos hB_pos h1 h2
    have hC_pos : 0 < u.num * u.num * (u_prev.den * u_prev.den) * y.num * x1.den :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos u.num_pos u.num_pos)
        (Int.mul_pos u_prev.den_pos u_prev.den_pos)) y.num_pos) x1.den_pos
    have hr1' : u.num * u.num * (u_prev.den * u_prev.den) * y.num * x1.den <
                x1.num * (u.den * u.den * (u_prev.num * u_prev.num) * y.den) := by
      simp only [PosQ.Lt, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq] at hr1
      exact hr1
    have h123 := mul_lt_mul_pos (Int.mul_pos hA_pos hB_pos) hC_pos h12 hr1'
    let K : Int := (u_prev.num * u_prev.num) * (u_prev.den * u_prev.den) *
                   (u.num * u.num) * (u.den * u.den) * x1.num
    have hK_pos : 0 < K :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
        (Int.mul_pos u_prev.num_pos u_prev.num_pos)
        (Int.mul_pos u_prev.den_pos u_prev.den_pos))
        (Int.mul_pos u.num_pos u.num_pos))
        (Int.mul_pos u.den_pos u.den_pos)) x1.num_pos
    simp only [PosQ.Lt, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq, PosQ.sub1]
    have eL : (u_next.num * u_next.num * (u.den * u.den) * x2.num * (x1.den * x2.den * y.num)) * K =
              ((u_prev.num * u_next.num) * (x1.num * u.den * u.den) *
               ((u_prev.num * u_next.num) * (x2.num * u.den * u.den))) *
              (u.num * u.num * (u_prev.den * u_prev.den) * y.num * x1.den) * x2.den := by
      dsimp only [K]; ac_rfl
    have eR : ((x1.num - x1.den) * (x2.num - x2.den) * y.den *
               (u_next.den * u_next.den * (u.num * u.num) * x2.den)) * K =
              ((x1.num - x1.den) * (u.num * u.num) * (u_prev.den * u_next.den) *
               ((x2.num - x2.den) * (u.num * u.num) * (u_prev.den * u_next.den))) *
              (x1.num * (u.den * u.den * (u_prev.num * u_prev.num) * y.den)) * x2.den := by
      dsimp only [K]; ac_rfl
    have h123x := Int.mul_lt_mul_of_pos_right h123 x2.den_pos
    rw [← eL, ← eR] at h123x
    exact Int.lt_of_mul_lt_mul_right h123x (Int.le_of_lt hK_pos)

  have hpart2 := PosQ.lt_trans hbound2 hz
  have hpart3 := PosQ.lt_trans hbound3 hz

  have hpart1 : PosQ.Lt (PosQ.sq u_next) z := by
    have hlift : PosQ.Lt (PosQ.sq u_next) (PosQ.mul (PosQ.div (PosQ.sq u_next) (PosQ.sq u)) x1) := by
      simp only [PosQ.Lt, PosQ.mul, PosQ.div, PosQ.inv, PosQ.sq] at *
      have hpos : 0 < (u_next.num * u_next.num) * (u_next.den * u_next.den) :=
        Int.mul_pos (Int.mul_pos u_next.num_pos u_next.num_pos) (Int.mul_pos u_next.den_pos u_next.den_pos)
      have h := Int.mul_lt_mul_of_pos_left hx1 hpos
      have eL : u_next.num * u_next.num * (u_next.den * u_next.den * (u.num * u.num) * x1.den) =
                (u_next.num * u_next.num) * (u_next.den * u_next.den) * (u.num * u.num * x1.den) := by ac_rfl
      have eR : u_next.num * u_next.num * (u.den * u.den) * x1.num * (u_next.den * u_next.den) =
                (u_next.num * u_next.num) * (u_next.den * u_next.den) * (x1.num * (u.den * u.den)) := by ac_rfl
      rw [eL, eR]
      exact h
    exact PosQ.lt_trans hlift hpart2

  exact ⟨hpart1, hpart2, hpart3⟩

/-- Full Arbitrary-Level Grid Induction Closure over `Nat`:
    For ANY horizon `L >= 3`, ANY Chebyshev reference sequence `U : Nat -> PosQ` with
    `U m > 1` for `1 <= m <= L - 2` and Cassini identity `U m ^ 2 - 1 = U (m - 1) * U (m + 1)`,
    and ANY 2D gauge-renormalized super-solution grid `rtilde m i j` satisfying the level-2
    base invariant and the octahedron super-solution inequality at every `2 <= m <= L - 2`,
    every level `2 <= m <= L - 1` satisfies `rtilde m i j > (U m)^2` and both ratio bounds. -/
theorem full_grid_induction (L : Nat) (U : Nat → PosQ) (rtilde : Nat → Nat → Nat → PosQ)
    (hU_gt1 : ∀ m, 1 ≤ m → m + 2 ≤ L → PosQ.Lt PosQ.one (U m))
    (hU_cass : ∀ m, 1 ≤ m → m + 2 ≤ L →
      ((U m).num * (U m).num - (U m).den * (U m).den) * ((U (m - 1)).den * (U (m + 1)).den) =
      ((U (m - 1)).num * (U (m + 1)).num) * ((U m).den * (U m).den))
    (hbase : ∀ i j,
      PosQ.Lt (PosQ.sq (U 2)) (rtilde 2 i j) ∧
      PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq (U 2)) (PosQ.sq (U 1))) (rtilde 1 i j)) (rtilde 2 i j) ∧
      PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq (U 2)) (PosQ.sq (U 1))) (rtilde 1 (i + 1) (j + 1))) (rtilde 2 i j))
    (hrec : ∀ m i j, 2 ≤ m → m + 2 ≤ L →
      ∀ (h1 : PosQ.Lt PosQ.one (rtilde m i j)) (h2 : PosQ.Lt PosQ.one (rtilde m (i + 1) (j + 1))),
      PosQ.Lt (PosQ.div (PosQ.mul (PosQ.sub1 (rtilde m i j) h1)
                                  (PosQ.sub1 (rtilde m (i + 1) (j + 1)) h2))
                        (rtilde (m - 1) (i + 1) (j + 1)))
              (rtilde (m + 1) i j)) :
    ∀ m, 2 ≤ m → m + 1 ≤ L → ∀ i j,
      PosQ.Lt (PosQ.sq (U m)) (rtilde m i j) ∧
      PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq (U m)) (PosQ.sq (U (m - 1)))) (rtilde (m - 1) i j)) (rtilde m i j) ∧
      PosQ.Lt (PosQ.mul (PosQ.div (PosQ.sq (U m)) (PosQ.sq (U (m - 1)))) (rtilde (m - 1) (i + 1) (j + 1))) (rtilde m i j) := by
  intro m hm2 hmL
  induction m with
  | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.succ_pos 1))
  | succ k ih =>
    cases k with
    | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.lt_succ_self 1))
    | succ r =>
      cases r with
      | zero =>
        intro i j
        exact hbase i j
      | succ t =>
        let m' : Nat := t + 2
        have hm'2 : 2 ≤ m' := Nat.le_add_left 2 t
        have hm'1 : 1 ≤ m' := Nat.le_trans (Nat.le_succ 1) hm'2
        have hm'L2 : m' + 2 ≤ L := hmL
        have hm'L1 : m' + 1 ≤ L := Nat.le_trans (Nat.le_succ (m' + 1)) hm'L2
        have ih_m' := ih hm'2 hm'L1
        intro i j
        have h_ij := ih_m' i j
        have h_i1j1 := ih_m' (i + 1) (j + 1)
        have hUm'_gt1 := hU_gt1 m' hm'1 hm'L2
        have hUm'_sq_gt1 : PosQ.Lt PosQ.one (PosQ.sq (U m')) := by
          simp only [PosQ.Lt, PosQ.sq, PosQ.mul, PosQ.one] at *
          have h1 : (U m').den < (U m').num := by
            rw [Int.one_mul, Int.mul_one] at hUm'_gt1
            exact hUm'_gt1
          have h2 : (U m').den * (U m').den < (U m').num * (U m').den :=
            Int.mul_lt_mul_of_pos_right h1 (U m').den_pos
          have h3 : (U m').num * (U m').den < (U m').num * (U m').num :=
            Int.mul_lt_mul_of_pos_left h1 (U m').num_pos
          rw [Int.one_mul, Int.mul_one]
          exact Int.lt_trans h2 h3
        have hx1_gt1 : PosQ.Lt PosQ.one (rtilde m' i j) := PosQ.lt_trans hUm'_sq_gt1 h_ij.1
        have hx2_gt1 : PosQ.Lt PosQ.one (rtilde m' (i + 1) (j + 1)) := PosQ.lt_trans hUm'_sq_gt1 h_i1j1.1
        have hstep_rec := hrec m' i j hm'2 hm'L2 hx1_gt1 hx2_gt1
        exact inductive_step_chebyshev
          (U (m' - 1)) (U m') (U (m' + 1))
          (rtilde m' i j) (rtilde m' (i + 1) (j + 1)) (rtilde (m' - 1) (i + 1) (j + 1))
          (rtilde (m' + 1) i j)
          (hU_cass m' hm'1 hm'L2)
          h_ij.1 h_i1j1.1
          h_ij.2.2 h_i1j1.2.1
          hx1_gt1 hx2_gt1
          hstep_rec

/-! ## Section 5: Exact Determinant Formulas, Desnanot-Jacobi, and Integral Lift Identities -/

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * det2 a22 a23 a32 a33 - a12 * det2 a21 a23 a31 a33 + a13 * det2 a21 a22 a31 a32

def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 -
  a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44 +
  a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44 -
  a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Universal 3x3 Desnanot-Jacobi Identity over `Int`. -/
theorem desnanot_jacobi_3x3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det2 a11 a12 a21 a22 * det2 a22 a23 a32 a33 -
    det2 a12 a13 a22 a23 * det2 a21 a22 a31 a32 =
    a22 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  unfold det3 det2
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
  have t1 : a11 * a22 * (a22 * a33) = a22 * (a11 * (a22 * a33)) := by ac_rfl
  have t2 : a11 * a22 * (a23 * a32) = a22 * (a11 * (a23 * a32)) := by ac_rfl
  have t3 : a12 * a21 * (a22 * a33) = a22 * (a12 * (a21 * a33)) := by ac_rfl
  have t4 : a12 * a21 * (a23 * a32) = a12 * a23 * (a21 * a32) := by ac_rfl
  have t5 : a12 * a23 * (a22 * a31) = a22 * (a12 * (a23 * a31)) := by ac_rfl
  have t6 : a13 * a22 * (a21 * a32) = a22 * (a13 * (a21 * a32)) := by ac_rfl
  have t7 : a13 * a22 * (a22 * a31) = a22 * (a13 * (a22 * a31)) := by ac_rfl
  omega

/-- Exact Universal Determinant Identity for 1-step Integral Lift `L_eps(T)` on 2x2 -> 3x3. -/
theorem lift_det_2_to_3 (t11 t12 t21 t22 e : Int) :
    det3
      1 1 1
      1 (1 + e * t11) (1 + e * (t11 + t12))
      1 (1 + e * (t11 + t21)) (1 + e * (t11 + t12 + t21 + t22)) =
    e * e * det2 t11 t12 t21 t22 := by
  unfold det3 det2
  simp only [Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one]
  have s1 : e * t11 * (e * t22) = e * e * (t11 * t22) := by ac_rfl
  have s2 : e * t12 * (e * t21) = e * e * (t12 * t21) := by ac_rfl
  have s3 : e * t11 * (e * t12) = e * t12 * (e * t11) := by ac_rfl
  have s4 : e * t11 * (e * t21) = e * t21 * (e * t11) := by ac_rfl
  omega

/-- 4x4 Determinant-Cross-Ratio Obstruction Criterion (constructive, zero Classical.choice):
    If `b22 > 0`, `m11 * m22 - m12 * m21 = b22 * detA`, and `m11 * m22 < m12 * m21`, then `detA < 0`. -/
theorem det4_neg_of_3x3_minor_gap (detA b22 m11 m12 m21 m22 : Int)
    (hb22 : 0 < b22)
    (hdj : m11 * m22 - m12 * m21 = b22 * detA)
    (hgap : m11 * m22 < m12 * m21) :
    detA < 0 := by
  have hprod : b22 * detA < 0 := by omega
  by_cases hlt : detA < 0
  · exact hlt
  · have hge : 0 ≤ detA := by omega
    have hmul : 0 ≤ b22 * detA := Int.mul_nonneg (Int.le_of_lt hb22) hge
    omega

/-! ## Section 6: Kernel-Checked Explicit Integer Witnesses for Theorems 2, 3, and Boundary `s = k` -/

def isContigTP3 (A : Fin 4 → Fin 4 → Int) : Bool :=
  let ok1 := (List.finRange 4).all fun i => (List.finRange 4).all fun j => 0 < A i j
  let ok2 := (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    0 < det2 (A i.castSucc j.castSucc) (A i.castSucc j.succ)
             (A i.succ j.castSucc) (A i.succ j.succ)
  let ok3 := (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    0 < det3 (A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)
  ok1 && ok2 && ok3

def det4Mat (A : Fin 4 → Fin 4 → Int) : Int :=
  det4 (A 0 0) (A 0 1) (A 0 2) (A 0 3)
       (A 1 0) (A 1 1) (A 1 2) (A 1 3)
       (A 2 0) (A 2 1) (A 2 2) (A 2 3)
       (A 3 0) (A 3 1) (A 3 2) (A 3 3)

def contigM2 (A : Fin 4 → Fin 4 → Int) (i j : Fin 3) : Int :=
  det2 (A i.castSucc j.castSucc) (A i.castSucc j.succ)
       (A i.succ j.castSucc) (A i.succ j.succ)

def detM2 (A : Fin 4 → Fin 4 → Int) : Int :=
  det3 (contigM2 A 0 0) (contigM2 A 0 1) (contigM2 A 0 2)
       (contigM2 A 1 0) (contigM2 A 1 1) (contigM2 A 1 2)
       (contigM2 A 2 0) (contigM2 A 2 1) (contigM2 A 2 2)

/-- Explicit integer 4x4 unweighted obstruction witness (Theorem 3, Lambda = 100):
    Derived from `R1 = [[1001/1000, 2, 1001/1000], [2, 40000, 2], [1001/1000, 2, 1001/1000]]`
    via positive diagonal scaling (leaving all cross-ratios and minor signs invariant). -/
def A_obs_v : Fin 4 → Fin 4 → Int
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1000000
  | 1, 0 => 1000
  | 1, 1 => 1001
  | 1, 2 => 2002
  | 1, 3 => 2004002000
  | 2, 0 => 1000
  | 2, 1 => 2002
  | 2, 2 => 160160000
  | 2, 3 => 320640320000000
  | 3, 0 => 1000000
  | 3, 1 => 2004002
  | 3, 2 => 320640320000
  | 3, 3 => 642563842561280000

/-- Kernel-checked 4x4 unweighted obstruction witness (Lambda = 100):
    strictly TP_3, Dodgson matrix M^(2)(A) itself strictly TP with all contiguous 2x2 cross-ratios > 100,
    yet det(A) < 0. -/
theorem obstruction_4x4_lambda100_witness :
    isContigTP3 A_obs_v = true ∧
    0 < detM2 A_obs_v ∧
    det4Mat A_obs_v < 0 ∧
    (∀ i j : Fin 2,
      100 * (contigM2 A_obs_v i.castSucc j.succ * contigM2 A_obs_v i.succ j.castSucc) <
      contigM2 A_obs_v i.castSucc j.castSucc * contigM2 A_obs_v i.succ j.succ) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Base 3x3 scaled Toeplitz matrix `10^7 * T_3(b=71/100, eta=1/1000)`. -/
def T3_71 : Fin 3 → Fin 3 → Int
  | 0, 0 => 10000000
  | 0, 1 => 7100000
  | 0, 2 => 5041
  | 1, 0 => 7100000
  | 1, 1 => 10000000
  | 1, 2 => 7100000
  | 2, 0 => 5041
  | 2, 1 => 7100000
  | 2, 2 => 10000000

def prefixSum3 (T : Fin 3 → Fin 3 → Int) (i j : Fin 4) : Int :=
  ((List.finRange 3).filter (fun r => r.val < i.val)).foldl
    (fun acc r => acc +
      ((List.finRange 3).filter (fun s => s.val < j.val)).foldl
        (fun acc2 s => acc2 + T r s) 0) 0

/-- Scaled integral lift `10^13 * L_{10^{-6}}(10^{-7} T3_71)`. -/
def A_sharp_k3_n4 (i j : Fin 4) : Int :=
  10000000000000 + prefixSum3 T3_71 i j

/-- Kernel-checked 4x4 sharpness witness for `(k=3, s=4, n=4)`:
    strictly TP_3, det(A) < 0, and normalized ratios exceeding 198/100 (Form II) and 98/100 (Form I)
    versus sharp thresholds 2 and 1. -/
theorem sharpness_k3_n4_witness :
    isContigTP3 A_sharp_k3_n4 = true ∧
    det4Mat A_sharp_k3_n4 < 0 ∧
    (∀ i j : Fin 2,
      let b00 := contigM2 A_sharp_k3_n4 i.castSucc j.castSucc
      let b01 := contigM2 A_sharp_k3_n4 i.castSucc j.succ
      let b10 := contigM2 A_sharp_k3_n4 i.succ j.castSucc
      let b11 := contigM2 A_sharp_k3_n4 i.succ j.succ
      let r1a_n := A_sharp_k3_n4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      let r1a_d := A_sharp_k3_n4 ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩
      let r1b_n := A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      let r1b_d := A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 2, by omega⟩ ⟨j.val + 1, by omega⟩
      let r2_n := b00 * b11
      let r2_d := b01 * b10
      (198 * 198) * (r2_d * r2_d) * (r1a_n * r1b_n) < (100 * 100) * (r2_n * r2_n) * (r1a_d * r1b_d) ∧
      (98 * 98) * (r2_d * r2_d) * (r1a_n * r1b_n) < (100 * 100) * ((r2_n - r2_d) * (r2_n - r2_d)) * (r1a_d * r1b_d)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Boundary `s = k` non-strict 3x3 witness: strictly TP_2, `R^{(2)}_{1,1} = 1`, `det(A) = 0`. -/
def A_boundary_3x3 : Fin 3 → Fin 3 → Int
  | 0, 0 => 2
  | 0, 1 => 2
  | 0, 2 => 2
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 2, 0 => 2
  | 2, 1 => 6
  | 2, 2 => 18

theorem boundary_s_eq_k_nonstrict_witness :
    (∀ i j : Fin 3, 0 < A_boundary_3x3 i j) ∧
    (∀ i j : Fin 2, 0 < det2 (A_boundary_3x3 i.castSucc j.castSucc) (A_boundary_3x3 i.castSucc j.succ)
                             (A_boundary_3x3 i.succ j.castSucc) (A_boundary_3x3 i.succ j.succ)) ∧
    det3 (A_boundary_3x3 0 0) (A_boundary_3x3 0 1) (A_boundary_3x3 0 2)
         (A_boundary_3x3 1 0) (A_boundary_3x3 1 1) (A_boundary_3x3 1 2)
         (A_boundary_3x3 2 0) (A_boundary_3x3 2 1) (A_boundary_3x3 2 2) = 0 := by
  refine ⟨by decide, by decide, by decide⟩

end HigherOrderKV
