import Std

/- Algebraic certificates for the frozen sixth.md, sha256 prefix 3275d82f.
These are scalar, NOT operator estimates or a formal proof of the density theorem.
No floating point, no external solver; denominators cleared in all comparisons. -/

namespace Guards
open Lean.Grind
open OrderedRing
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

theorem monoMul {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a*c ≤ b*d :=
  Std.le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem powNN {a : R} (h : 0 ≤ a) (k : Nat) : 0 ≤ a^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact Std.le_of_lt zero_lt_one
  | succ k ih => rw [Semiring.pow_succ]; exact mul_nonneg ih h

theorem monoPow {a b : R} (ha : 0 ≤ a) (h : a ≤ b) (k : Nat) : a^k ≤ b^k := by
  induction k with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; exact Std.le_refl _
  | succ k ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact monoMul ih h ha (powNN (Std.le_trans ha h) k)

/-- First block, with v = 1-u in the application. -/
theorem firstBlock (u v : R) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    46656*u*v^5 ≤ 3125*(u+v)^6 := by
  have hp : 0 ≤ 125*u^4 + 800*u^3*v + 2190*u^2*v^2 + 3344*u*v^3 + 3125*v^4 := by
    have h1 := powNN hu 4
    have h2 := mul_nonneg (powNN hu 3) hv
    have h3 := mul_nonneg (powNN hu 2) (powNN hv 2)
    have h4 := mul_nonneg hu (powNN hv 3)
    have h5 := powNN hv 4
    grind
  have := mul_nonneg (sq_nonneg (a:=5*u-v)) hp
  grind

/-- Second block; exact sum-of-squares proof, no frequency signs assumed. -/
theorem crossBlock (u v : R) : 20*u*v*(u-v)^2 ≤ 3*(u^4+v^4) := by
  have h := sq_nonneg (a:=3*(u^2+v^2)-10*u*v)
  have h' := sq_nonneg (a:=u*v)
  grind

/-- Diagonal part of Q: squared form of w(x-w²) ≤ 2x^(3/2)/(3√3). -/
theorem qDiagonal (x w : R) (h : w^2 ≤ x) :
    27*w^2*(x-w^2)^2 ≤ 4*x^3 := by
  have hw := sq_nonneg (a:=w)
  have := mul_nonneg (sq_nonneg (a:=x-3*w^2)) (show 0 ≤ 4*x-3*w^2 by grind)
  grind

/-- Integer comparisons at x = 3/40. b^5 is compared after raising to the fourth power. -/
theorem breakpoints :
    3*100^4 < 40*53^4 ∧ 3*100^2 < 40*28^2 ∧ 5^2 < 3^3 ∧
    5^5*5^5 < 6^6*3^5 ∧
    3^10*3^7*5^3*100^20 < 20^10*40^7*21^20 ∧
    216*(153^2*28*3*40+9*100^3*5)*10^5 < 13^5*100^3*40^2*5 ∧
    60^5+130^5+5*21^2*(60+130)*(60^2+130^2+21^2) = 46680131950 ∧
    46680131950 < 5*100^5 ∧
    43^4*(100*43*40+9*43^2-36*40^2) * 10000 > 10127*108*40^6 := by
  decide +kernel

/-- Scalar trace majorant, r = x^(1/5). -/
theorem cost (a b c r : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r)
    (ua : 100*a ≤ 60*r) (ub : 100*b ≤ 21*r) (uc : 100*c ≤ 130*r) :
    a^5+c^5+5*b^2*(a+c)*(a^2+c^2+b^2) < 5*r^5 := by
  have ar : 0 ≤ 100*a := by grind
  have br : 0 ≤ 100*b := by grind
  have cr : 0 ≤ 100*c := by grind
  have a5 := monoPow ar ua 5
  have c5 := monoPow cr uc 5
  have a2 := monoPow ar ua 2
  have b2 := monoPow br ub 2
  have c2 := monoPow cr uc 2
  have m := monoMul b2 (show 100*(a+c) ≤ 190*r by grind) (by grind) (sq_nonneg (a:=21*r))
  have h := monoMul m (show 10000*(a^2+c^2+b^2) ≤ 20941*r^2 by grind)
    (by have := sq_nonneg (a:=a); have := sq_nonneg (a:=b); have := sq_nonneg (a:=c); grind)
    (mul_nonneg (sq_nonneg (a:=21*r)) (by grind))
  have rp := mul_pos (mul_pos (mul_pos (mul_pos hr hr) hr) hr) hr
  grind

/-- 108 y F_y(r), clearing the only denominator involving a variable. -/
theorem variation (y r : R) (hy : 1 ≤ y) (hr : 0 ≤ r) :
    0 < (400-120*r)*y + 9*y^2*(r^4+2*r^3+3*r^2+4*r+5) - 36*(r^2+2*r+3) := by
  have h := sq_nonneg (a:=2*r^2-1)
  have h' := mul_nonneg (sq_nonneg (a:=4*r-7)) (show 0 ≤ 2*r+7 by grind)
  have base : 0 < 9*r^4+18*r^3-9*r^2-156*r+337 := by grind
  have scaled := mul_pos (show 0 < y by grind) base
  have hx : 0 ≤ y-1 := by grind
  have d1 := mul_nonneg hx (show 0 ≤ r^2+2*r+3 by have := sq_nonneg (a:=r); grind)
  have d2 := mul_nonneg (mul_nonneg hx (show 0 ≤ y by grind))
     (show 0 ≤ r^4+2*r^3+3*r^2+4*r+5 by
        have := powNN hr 4; have := powNN hr 3; have := powNN hr 2; grind)
  grind

/-- High-moment main term exceeds 1.0127 on y≥43/40. -/
theorem highMain (y : R) (hy : 43 ≤ 40*y) :
    10127*108 < 10000*y^4*(100*y+9*y^2-36) := by
  have y2 := monoPow (show 0 ≤ (43:R) by grind) hy 2
  have y4 := monoPow (show 0 ≤ (43:R) by grind) hy 4
  have h := monoMul y4
    (show 131041 ≤ 1600*(100*y+9*y^2-36) by grind)
    (by grind) (powNN (show 0 ≤ 40*y by grind) 4)
  grind

#print axioms firstBlock
#print axioms crossBlock
#print axioms qDiagonal
#print axioms breakpoints
#print axioms cost
#print axioms variation
#print axioms highMain
end Guards
