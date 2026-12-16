import G12.ColumnSplit
import G12.TraceMix
import G12.Deficit
import G12.Projection
import G12.Small
noncomputable section
namespace G12.Finite
open Finset Matrix G12.Projection G12.TraceMix
open scoped BigOperators ComplexConjugate Classical ComplexOrder
variable {G : Type} [AddCommGroup G] [Fintype G]

def phase (f : G → ℝ) (h : Dual G) := unit (ft f h)
def redft (f : G → ℝ) (h : Dual G) := if h=0 then (0:ℂ) else ft f h

def bil (g : G → ℝ) (x y : G → G → ℂ) :=
  𝔼 z, 𝔼 a, conj (x a z) * y a z * (g z : ℂ)

def purecol (f : G → ℝ) (i j : Dual G) (a z : G) :=
  phase f i * ((i+j) a * conj (j z))

lemma purebil (f g : G → ℝ) (i j k l : Dual G) :
    bil g (purecol f i j) (purecol f k l) =
    if i+j=k+l then conj (phase f i) * phase f k * ft g (i-k) else 0 := by
  have horth : (𝔼 a, conj ((i+j) a) * ((k+l) a)) = if i+j=k+l then 1 else 0 := by
    have h := AddChar.wInner_cWeight_eq_boole (i+j) (k+l)
    rw [RCLike.wInner_cWeight_eq_expect] at h
    simpa only [RCLike.inner_apply, mul_comm] using h
  have sub (z : G) : (j z * conj (l z)) = conj ((l-j) z) := by
    rw [AddChar.sub_apply, j.map_neg_eq_inv, j.inv_apply_eq_conj]
    simp [mul_comm]
  have mid : bil g (purecol f i j) (purecol f k l) =
      (𝔼 a, conj ((i+j) a) * ((k+l) a)) *
      (conj (phase f i) * phase f k * ft g (l-j)) := by
    unfold bil ft
    simp only [mul_expect]
    refine expect_congr rfl fun z _ => ?_
    rw [expect_mul]
    refine expect_congr rfl fun a _ => ?_
    simp only [purecol,map_mul,starRingEnd_self_apply,← sub z]
    ring
  rw [mid,horth]
  split
  · rename_i h
    have h' : l-j = i-k := by rw [sub_eq_sub_iff_add_eq_add]; exact (add_comm l k).trans h.symm
    simp [h']
  · simp

lemma bil_four (f g : G → ℝ) (i j k l : Dual G) :
    bil g (q f i j) (q f k l) =
      if i+j=k+l then
        phase f k * (conj (phase f i)*ft g (i-k) - conj (phase f j)*ft g (j-k)) -
        phase f l * (conj (phase f i)*ft g (i-l) - conj (phase f j)*ft g (j-l)) else 0 := by
  have h : bil g (q f i j) (q f k l) =
    (bil g (purecol f i j) (purecol f k l) - bil g (purecol f j i) (purecol f k l)) -
    (bil g (purecol f i j) (purecol f l k) - bil g (purecol f j i) (purecol f l k)) := by
    simp only [bil,← expect_sub_distrib]
    refine expect_congr rfl fun z _ => expect_congr rfl fun a _ => ?_
    simp only [q,purecol,phase,map_sub]
    ring
  simp only [h,purebil,add_comm j i,add_comm l k]
  split <;> ring

variable [LinearOrder (Dual G)]

def qmatrix (f g : G → ℝ) : Matrix (E (Dual G)) (E (Dual G)) ℂ :=
  R (u f) (ft g) (phase f)

lemma qmatrix_entry (f g : G → ℝ) (e e' : E (Dual G)) :
    qmatrix f g e e' =
      (Real.sqrt (d (u f) e) : ℂ) * (Real.sqrt (d (u f) e') : ℂ) *
        (bil g (q f e.1.1 e.1.2) (q f e'.1.1 e'.1.2) / 2) := by
  simp only [qmatrix,R,Matrix.of_apply,entry,d,bil_four]
  split <;> simp

theorem qmatrix_block (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) :
    qmatrix f f = blockQ f := by
  ext e e'
  rw [qmatrix_entry, secondEntry f hn]
  rfl

def qroot (f g : G → ℝ) : Matrix (G × G) (E (Dual G)) ℂ :=
  Matrix.of fun p e =>
    wvec g p * (Real.sqrt (d (u f) e) : ℂ) *
      q f e.1.1 e.1.2 p.1 (p.1 + p.2) * (Real.sqrt 2 : ℂ) / 2

theorem qmatrix_psd (f g : G → ℝ) (hn : ∀ z, 0 ≤ g z) : (qmatrix f g).PosSemidef := by
  suffices h : qmatrix f g = (qroot f g)ᴴ * qroot f g by
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  ext e e'
  let t : G × G → ℂ := fun p =>
    conj (q f e.1.1 e.1.2 p.1 (p.1+p.2)) * q f e'.1.1 e'.1.2 p.1 (p.1+p.2)
  have h : (∑ p, (wvec g p)^2 * t p) = bil g (q f e.1.1 e.1.2) (q f e'.1.1 e'.1.2) := by
    rw [weightedMean g hn]
    simp [t,bil,mul_comm]
  rw [qmatrix_entry,← h,sum_div,mul_sum,Matrix.mul_apply]
  refine sum_congr rfl fun p _ => ?_
  simp only [qroot,t,conjTranspose_apply,of_apply,Complex.star_def,wvec,map_div₀,map_ofNat,
    map_mul, Complex.conj_ofReal]
  linear_combination -((weights g p : ℂ)^2 *
    (Real.sqrt (d (u f) e) : ℂ) * (Real.sqrt (d (u f) e') : ℂ) * t p / 4) * sqrt2_sq

omit [LinearOrder (Dual G)] in
lemma ft_one (i : Dual G) : ft (fun _ : G => 1) i = if i=0 then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole i (0 : Dual G)
  rw [RCLike.wInner_cWeight_eq_expect] at h
  simpa [ft,RCLike.inner_apply] using h

omit [LinearOrder (Dual G)] in
lemma un (f : G → ℝ) (i : Dual G) : 0 ≤ u f i := by unfold u; split <;> simp

lemma qmatrix_unit (f : G → ℝ) :
    qmatrix f (fun _ => 1) = diagR (d (u f)) := by
  ext e e'
  by_cases he : e=e'
  · subst e'
    rw [diagR,diagonal_apply_eq]
    rcases e with ⟨⟨i,j⟩,h⟩
    change i < j at h
    have hh (k : Dual G) : phase f k * conj (phase f k) = 1 := by
      rw [mul_comm]; exact unit_back _
    simp only [qmatrix,R,Matrix.of_apply,entry,d,ft_one,sub_eq_zero,if_true,if_neg h.ne,
      if_neg h.ne',mul_zero,mul_one,sub_zero,zero_sub,mul_neg,sub_neg_eq_add,hh,← sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg (un f i) (un f j))]
    ring
  · rw [diagR,diagonal_apply_ne _ he]
    rcases e with ⟨⟨i,j⟩,h⟩
    rcases e' with ⟨⟨k,l⟩,h'⟩
    change i < j at h
    change k < l at h'
    simp only [qmatrix,R,Matrix.of_apply,entry,ft_one,sub_eq_zero]
    split
    · rename_i hg
      have ik : i≠k := by
        rintro rfl
        have hl := add_left_cancel hg
        subst l
        exact he rfl
      have il : i≠l := by
        rintro rfl
        rw [add_comm k i] at hg
        exact h.not_ge ((add_left_cancel hg).le.trans h'.le)
      have jk : j≠k := by
        rintro rfl
        rw [add_comm i j] at hg
        exact h'.not_ge ((add_left_cancel hg).symm.le.trans h.le)
      have jl : j≠l := by
        rintro rfl
        exact ik (add_right_cancel hg)
      simp [ik,il,jk,jl]
    · rfl

lemma qmatrix_linear (f g h : G → ℝ) (a b : ℝ) :
    qmatrix f (fun z => a*g z + b*h z) = a • qmatrix f g + b • qmatrix f h := by
  ext e e'
  simp only [add_apply,smul_apply, Complex.real_smul, qmatrix_entry, bil, Complex.ofReal_add,
    Complex.ofReal_mul, mul_add, expect_add_distrib, add_div]
  have hb (c : ℝ) (v : G → ℝ) (x y : G → G → ℂ) :
      (𝔼 z, 𝔼 r, conj (x r z) * y r z * ((c:ℂ) * v z)) =
      (c:ℂ) * (𝔼 z, 𝔼 r, conj (x r z) * y r z * (v z : ℂ)) := by
    simp only [mul_expect]
    exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  simp only [hb]
  ring

omit [LinearOrder (Dual G)] in
lemma ft_sub_one (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    ft (fun z => f z - 1) = redft f := by
  funext i
  have a : ft (fun z => f z - 1) i = ft f i - ft (fun _ => 1) i := by
    simp only [ft,Complex.ofReal_sub,sub_mul,expect_sub_distrib]
  rw [a,ft_one]
  by_cases h : i=0
  · simp [redft,h,ft,hf]
  · simp [redft,h]

lemma qmatrix_red (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    qmatrix f (fun z => f z - 1) = R (u f) (redft f) (phase f) := by
  rw [qmatrix,ft_sub_one f hf]

theorem blockQ_expansion (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    blockQ f = diagR (d (u f)) + R (u f) (redft f) (phase f) := by
  rw [← qmatrix_unit,← qmatrix_red f hf,← qmatrix_block f hn]
  simpa using qmatrix_linear f (fun _ => 1) (fun z => f z - 1) 1 1

theorem sandwich (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (k : ℝ) (hk : 1 ≤ k) (hc : ∀ z, f z ≤ k+1) :
    (k • diagR (d (u f)) + R (u f) (redft f) (phase f)).PosSemidef ∧
    (k • diagR (d (u f)) - R (u f) (redft f) (phase f)).PosSemidef := by
  rw [← qmatrix_unit,← qmatrix_red f hf]
  constructor
  · have h := qmatrix_psd f (fun z => k*1 + 1*(f z - 1)) (by intro z; linarith [hn z])
    rw [qmatrix_linear f (fun _ => 1) (fun z => f z - 1) k 1, one_smul] at h
    exact h
  · have h := qmatrix_psd f (fun z => k*1 + (-1)*(f z - 1)) (by intro z; linarith [hc z])
    rw [qmatrix_linear f (fun _ => 1) (fun z => f z - 1) k (-1), neg_one_smul,← sub_eq_add_neg] at h
    exact h

omit [LinearOrder (Dual G)] in
lemma red_norm (f : G → ℝ) (i : Dual G) : ‖redft f i‖ = u f i := by
  by_cases h : i=0 <;> simp [redft,u,h]

omit [LinearOrder (Dual G)] in
lemma red_neg (f : G → ℝ) (i : Dual G) : redft f (-i) = conj (redft f i) := by
  by_cases h : i=0 <;> simp [redft,h,ftNeg]

omit [LinearOrder (Dual G)] in
lemma phase_norm (f : G → ℝ) (i : Dual G) : ‖phase f i‖ = 1 := by
  by_cases h : ft f i = 0 <;> simp [phase,unit,h]

omit [LinearOrder (Dual G)] in
lemma fourth_plus_one (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    (∑ i : Dual G, ‖ft f i‖^4) = 1 + G12.Deficit.X (u f) := by
  have h (i : Dual G) : ‖ft f i‖^4 = (if i=0 then 1 else 0) + (u f i)^4 := by
    by_cases h : i=0 <;> simp [h,ft,u,hf]
  simp only [h, sum_add_distrib, G12.Deficit.X]
  simp

#print axioms sandwich
#print axioms blockQ_expansion
#print axioms fourth_plus_one



end G12.Finite
