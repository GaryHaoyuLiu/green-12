import G12.Common
import Seventh
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

namespace G12.Large

set_option maxHeartbeats 600000 in
lemma tangent (y z : ℝ) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    (920*y^4+54*y^5-196*y^3)*(z-y) + (520*y^5+9*y^6-49*y^4)
       ≤ 640*y^3*z^2 - 120*y^2*z^3 + 9*z^6 - 49*z^4 := by
  have hy0 : 0 < y := by linarith
  have hv := Seventh.variation y (z/y) hy (div_nonneg hz hy0.le)
  apply sub_nonneg.mp
  convert (mul_nonneg (mul_nonneg (sq_nonneg (z-y)) (sq_nonneg y)) hv.le) using 1
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

lemma summed (p h : ι → ℝ) (y : ℝ) (hp : ∀ i, 0 ≤ p i) (hh : ∀ i, 0 ≤ h i)
    (hp1 : (∑ i, p i) = 1) (hpy : (∑ i, p i * h i) = y) (hy : 1 ≤ y) :
    520*y^5+9*y^6-49*y^4 ≤
      640*y^3*(∑ i, p i * h i^2) - 120*y^2*(∑ i, p i * h i^3)
        + 9*(∑ i, p i * h i^6) - 49*(∑ i, p i * h i^4) := by
  calc
    _ = (920*y^4+54*y^5-196*y^3)*((∑ i, p i * h i)-y*(∑ i, p i))
         + (520*y^5+9*y^6-49*y^4)*(∑ i, p i) := by rw [hpy, hp1]; ring
    _ ≤ _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (tangent y (h i) hy (hh i)) (hp i)]

theorem large (p h : ι → ℝ) (y t : ℝ) (hp : ∀ i, 0 ≤ p i) (hh : ∀ i, 0 ≤ h i)
    (hp1 : (∑ i, p i) = 1) (hpy : (∑ i, p i * h i) = y) (hy : 221/200 ≤ y)
    (ht : 25*y^5/27 + 20*y^2/9*(8*y*((∑ i, p i * h i^2)-y^2)/3 - ((∑ i, p i * h i^3)-y^3)/2)
       + (∑ i, p i * h i^6)/12 - 49*(∑ i, p i * h i^4)/108 ≤ t) :
    1 < t := by
  have hb := summed p h y hp hh hp1 hpy (by linarith)
  have he := Seventh.highMain y (by linarith)
  linarith

end G12.Large
#print axioms G12.Large.large
