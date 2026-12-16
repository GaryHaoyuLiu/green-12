import Guards

/- Independent algebraic lemmas for the seventh.md supplement (sha256 prefix 1295fa6e).
These statements deliberately stop short of the Fourier and matrix inequalities. -/
namespace Seventh
open Lean.Grind OrderedRing Guards
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

theorem rowDeficit (u v : R) : 4*u*v*(u-v)^2 ≤ (u^2-v^2)^2 := by
  have := sq_nonneg (a:=(u-v)^2)
  grind

theorem rowUnordered (u v : R) (hu : 0 ≤ u) (hv : u ≤ v) :
    27*u*v*(u-v)^2 ≤ 4*(u^4+v^4) := by
  have ht := mul_nonneg (mul_nonneg (show 0 ≤ v by grind) (sq_nonneg (a:=v-3*u)))
    (show 0 ≤ 4*v-3*u by grind)
  have := powNN hu 4
  grind

theorem tracePair (s t : R) (hs : 0 ≤ s) (ht : 0 ≤ t) : s^2*t+s*t^2 ≤ s^3+t^3 := by
  have := mul_nonneg (sq_nonneg (a:=s-t)) (show 0 ≤ s+t by grind)
  grind

theorem thresholds :
    21*100^4 < 200*57^4 ∧ 21^3*10000^2 < 200^3*341^2 ∧
    5^5*100^5 < 6^6*59^5 ∧ 59^5*1000 < 72*100^5 ∧
    4^9*6^3*21^7*1000^10 < 27^9*200^7*4*56^10 ∧
    385^2*21^3*1000^2 < 26^2*27*100^2*200^3 ∧
    10+10*6+5*6^2+6^3 = 466 ∧ 466*21^2*1000 < 5138*200^2 ∧
    5164*100^5 < 139^5*1000 ∧
    5*56*(59+139)*(59^2+139^2+560)*100 < 130*1000*100*10000 ∧
    100068*108*200^6 < 100000*221^4*(100*221*200+9*221^2-49*200^2) := by
  decide +kernel

/-- A rational tangent at 133/200 eliminates any calculus. -/
theorem deficitMax (v : R) (hv : 0 ≤ v) :
    1300*v-5138*v^10 < 784 := by
  have h1 := powNN hv 3
  have h2 := powNN hv 2
  have t1 := sq_nonneg (a:=(200*v)^5-133^5)
  have t2 := mul_nonneg (sq_nonneg (a:=200*v-133))
    (show 0 ≤ (200*v)^3+2*133*(200*v)^2+3*133^2*(200*v)+4*133^3 by grind)
  grind

/-- u=(x/x0)^(1/10). Use u^7≤u^5 and u^10≥2u^5-1. -/
theorem endpoint (u : R) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    72+5948*u^7 < 5000+1050*u^10 := by
  have h1 := monoPow hu hu' 5
  have h2 := monoPow hu hu' 2
  have h3 := mul_le_mul_of_nonneg_left h2 (powNN hu 5)
  have h4 := sq_nonneg (a:=u^5-1)
  grind

/- a,c denote normalized Schatten norms; b denotes *squared* normalized cross norm.
    u=(x/(21/200))^(1/10), v=delta^(1/10). -/
set_option maxHeartbeats 1200000 in
theorem small (a b c u v : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hA : 100*a ≤ 59) (hB : 1000*b ≤ 56*u^7*v) (hC : 100*c ≤ 139)
    (hc5 : 1000*c^5 ≤ (5164-5138*v^10)*u^7) :
    1000*(a^5+c^5+5*b*(a+c)*(a^2+c^2+b)) < 5000+1050*u^10 := by
  have a2 := monoPow (show 0 ≤ 100*a by grind) hA 2
  have a5 := monoPow (show 0 ≤ 100*a by grind) hA 5
  have c2 := monoPow (show 0 ≤ 100*c by grind) hC 2
  have up := powNN hu 7
  have uv := mul_nonneg up hv
  have ub := monoMul (monoPow hu hu' 7) hv' hv (powNN (show 0 ≤ (1:R) by grind) 7)
  have h1 := monoMul hB (show 100*(a+c) ≤ 198 by grind) (by grind) (by grind)
  have hp : 0 ≤ a^2+c^2+b := by
    have := sq_nonneg (a:=a); have := sq_nonneg (a:=c); grind
  have h2 := monoMul h1 (show 10000*(a^2+c^2+b) ≤ 23362 by grind) (by grind) (by grind)
  have h3 := mul_le_mul_of_nonneg_left (Std.le_of_lt (deficitMax v hv)) up
  have h4 := endpoint u hu hu'
  grind

theorem variation (y r : R) (hy : 1 ≤ y) (hr : 0 ≤ r) :
    0 < (400-120*r)*y + 9*y^2*(r^4+2*r^3+3*r^2+4*r+5) - 49*(r^2+2*r+3) := by
  have h := sq_nonneg (a:=9*r^2-11)
  have h' := mul_nonneg (sq_nonneg (a:=8*r-15)) (show 0 ≤ 4*r+15 by grind)
  have base : 0 < 9*r^4+18*r^3-22*r^2-182*r+298 := by grind
  have scaled := mul_pos (show 0 < y by grind) base
  have hx : 0 ≤ y-1 := by grind
  have d1 := mul_nonneg hx (show 0 ≤ r^2+2*r+3 by have := sq_nonneg (a:=r); grind)
  have d2 := mul_nonneg (mul_nonneg hx (show 0 ≤ y by grind))
     (show 0 ≤ r^4+2*r^3+3*r^2+4*r+5 by
        have := powNN hr 4; have := powNN hr 3; have := powNN hr 2; grind)
  grind

theorem highMain (y : R) (hy : 221 ≤ 200*y) :
    100068*108 < 100000*y^4*(100*y+9*y^2-49) := by
  have y2 := monoPow (show 0 ≤ (221:R) by grind) hy 2
  have y4 := monoPow (show 0 ≤ (221:R) by grind) hy 4
  have h := monoMul y4
    (show 2899569 ≤ 40000*(100*y+9*y^2-49) by grind)
    (by grind) (powNN (show 0 ≤ 200*y by grind) 4)
  grind

#print axioms rowDeficit
#print axioms rowUnordered
#print axioms tracePair
#print axioms thresholds
#print axioms deficitMax
#print axioms endpoint
#print axioms small
#print axioms variation
#print axioms highMain
end Seventh
