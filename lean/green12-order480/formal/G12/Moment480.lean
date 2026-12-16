import G12.Bridge

namespace G12.M480

lemma comb (C : ℝ) (hc : 7 ≤ C) :
    (48+C)*(C^2-125/4) ≤ 4*C^3 := by
  nlinarith only [mul_nonneg (show 0 ≤ C-7 by linarith) (sq_nonneg (C-10)),
    sq_nonneg (C-10-115/264)]

lemma penalty (C h q : ℝ) (hc : 7 ≤ C) (hq : q ≤ 1) (hN : C ≤ 480*q) :
    C^2-125/4 ≤ 4*h^2+q*(42-18*q)*(C-h)^2 := by
  by_cases hq' : 1/9 ≤ q
  · have ht : 2 ≤ q*(42-18*q) := by
      nlinarith only [mul_le_mul hq' (show 24 ≤ 42-18*q by linarith) (by norm_num) (by linarith : 0 ≤ q)]
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (C-h)),sq_nonneg (C-2*h),sq_nonneg h]
  · have ht : C/12 ≤ q*(42-18*q) := by
      nlinarith only [hN,mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ 2-18*q by linarith)]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right ht (sq_nonneg (C-h))) _)
    apply le_of_mul_le_mul_left _ (show 0 < 48+C by linarith)
    nlinarith only [comb C hc,sq_nonneg ((48+C)*h-C^2)]

theorem point (C h q K : ℝ) (hc : 7 ≤ C) (hq : q ≤ 1) (hN : C ≤ 480*q)
    (hK : h^4+(4*q-2*q^2)*h^2*(C-h)^2+q^2*(C-h)^4 ≤ K) :
    4*h^4-125/4*h^2 ≤ 9*K-C^2*h^2 := by
  nlinarith only [hK, mul_le_mul_of_nonneg_right (penalty C h q hc hq hN) (sq_nonneg h),
    sq_nonneg (h^2-3*q*(C-h)^2)]

lemma variation (y r : ℝ) (hy : 1 ≤ y) (hr : 0 ≤ r) :
    0 < 400*y-120*r*y+4*y^2*(r^4+2*r^3+3*r^2+4*r+5)-125/4*(r^2+2*r+3) := by
  have h : 0 < 400-120*r+4*(r^4+2*r^3+3*r^2+4*r+5)-125/4*(r^2+2*r+3) := by
    nlinarith only [mul_nonneg (sq_nonneg (r-5/2)) (show 0 ≤ r+5 by linarith),
      sq_nonneg (r-1), sq_nonneg (2*r^2-55/8)]
  have h1 := mul_pos (show 0 < y by linarith) h
  have h2 := mul_nonneg (show 0 ≤ y^2-y by nlinarith) (show 0 ≤ r^4+2*r^3+3*r^2+4*r+5 by positivity)
  have h3 := mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ r^2+2*r+3 by positivity)
  linarith only [h1,h2,h3]

lemma highMain (y : ℝ) (hy : 43/40 ≤ y) :
    108 < 100*y^5+4*y^6-125/4*y^4 := by
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) hy 4)
    (show 100*(43/40)+4*(43/40)^2-125/4 ≤ 100*y+4*y^2-125/4 by nlinarith)
    (by norm_num) (by positivity)
  nlinarith only [h]
set_option maxHeartbeats 600000 in
lemma tangent (y z : ℝ) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    (920*y^4+24*y^5-125*y^3)*(z-y) + (520*y^5+4*y^6-125/4*y^4)
       ≤ 640*y^3*z^2 - 120*y^2*z^3 + 4*z^6 - 125/4*z^4 := by
  have hy0 : 0 < y := by linarith
  have hv := variation y (z/y) hy (div_nonneg hz hy0.le)
  apply sub_nonneg.mp
  convert (mul_nonneg (mul_nonneg (sq_nonneg (z-y)) (sq_nonneg y)) hv.le) using 1
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

lemma summed (p h : ι → ℝ) (y : ℝ) (hp : ∀ i, 0 ≤ p i) (hh : ∀ i, 0 ≤ h i)
    (hp1 : (∑ i, p i) = 1) (hpy : (∑ i, p i * h i) = y) (hy : 1 ≤ y) :
    520*y^5+4*y^6-125/4*y^4 ≤
      640*y^3*(∑ i, p i * h i^2) - 120*y^2*(∑ i, p i * h i^3)
        + 4*(∑ i, p i * h i^6) - 125/4*(∑ i, p i * h i^4) := by
  calc
    _ = (920*y^4+24*y^5-125*y^3)*((∑ i, p i * h i)-y*(∑ i, p i))
         + (520*y^5+4*y^6-125/4*y^4)*(∑ i, p i) := by rw [hpy, hp1]; ring
    _ ≤ _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (tangent y (h i) hy (hh i)) (hp i)]

theorem large (p h : ι → ℝ) (y t : ℝ) (hp : ∀ i, 0 ≤ p i) (hh : ∀ i, 0 ≤ h i)
    (hp1 : (∑ i, p i) = 1) (hpy : (∑ i, p i * h i) = y) (hy : 43/40 ≤ y)
    (ht : 25*y^5/27 + 20*y^2/9*(8*y*((∑ i, p i * h i^2)-y^2)/3 - ((∑ i, p i * h i^3)-y^3)/2)
       + 4*(∑ i, p i * h i^6)/108 - 125/4*(∑ i, p i * h i^4)/108 ≤ t) :
    1 < t := by
  have hb := summed p h y hp hh hp1 hpy (by linarith)
  have he := highMain y (by linarith)
  linarith

end G12.M480
#print axioms G12.M480.large
