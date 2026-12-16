import G12.Common
/- Weighted finite rectangle inequality and local four-cycle test. -/
noncomputable section
namespace G12.Rect
open Finset Matrix
variable {n : Type*} [Fintype n]
variable (W : n → n → ℝ)
def mass (i : n × n) := W i.1 i.2 / (Fintype.card n : ℝ)^2
def kern (i j : n × n) := W i.1 j.2 * W j.1 i.2
def deg (i : n × n) := ∑ j, kern W i j * mass W j
def op : Matrix (n × n) (n × n) ℝ := Matrix.of fun i j =>
  √(mass W i) * √(mass W j) * kern W i j
def S [DecidableEq n] := op W + (1/3 : ℝ) • Matrix.diagonal (deg W)
def vol (i j : n × n) := mass W i * mass W j * kern W i j
def box (F : n × n → n × n → ℝ) := ∑ i, ∑ j, vol W i j * F i j
def sw (i j : n × n) := (i.1,j.2)

theorem vol_flip (i j : n × n) : vol W j i = vol W i j := by
  unfold vol kern
  ring
theorem vol_switch (i j : n × n) : vol W (sw i j) (sw j i) = vol W i j := by
  simp only [vol,kern,mass,sw]
  ring

theorem flip (F : n × n → n × n → ℝ) : box W (fun i j => F j i) = box W F := by
  unfold box
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by rw [vol_flip]))

theorem switch (F : n × n → n × n → ℝ) :
    box W (fun i j => F (sw i j) (sw j i)) = box W F := by
  change (∑ i, ∑ j, vol W i j * F (sw i j) (sw j i)) = _
  simp only [box,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  simp only [sw,vol,kern,mass]
  ring

theorem box_add (F H : n × n → n × n → ℝ) :
    box W (fun i j => F i j + H i j) = box W F + box W H := by
  simp [box,mul_add,sum_add_distrib]
theorem box_const (r : ℝ) (F : n × n → n × n → ℝ) :
    box W (fun i j => r * F i j) = r * box W F := by
  simp only [box,mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem rectRow (v : n × n → ℝ) :
    0 ≤ box W (fun i j => (v i+v (sw j i)) * (v (sw i j)+v j)) := by
  simp only [box,Fintype.sum_prod_type,sw]
  apply sum_nonneg
  intro a _
  rw [sum_comm]
  apply sum_nonneg
  intro c _
  have h := sq_nonneg (∑ b, (W a b*W c b/(Fintype.card n : ℝ)^2)*(v (a,b)+v (c,b)))
  rw [sq,sum_mul_sum] at h
  refine h.trans_eq ?_
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  simp only [vol,kern,mass]
  ring

theorem rectCol (v : n × n → ℝ) :
    0 ≤ box W (fun i j => (v i+v (sw i j)) * (v (sw j i)+v j)) := by
  have h := rectRow (fun a b => W b a) (fun p => v (p.2,p.1))
  simp only [box,Fintype.sum_prod_type,sw] at *
  refine h.trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  simp only [vol,kern,mass]
  ring

theorem mass_nonneg (hw : ∀ a b, 0 ≤ W a b) (i : n × n) : 0 ≤ mass W i := by
  exact div_nonneg (hw _ _) (sq_nonneg _)
omit [Fintype n] in
theorem kern_nonneg (hw : ∀ a b, 0 ≤ W a b) (i j : n × n) : 0 ≤ kern W i j :=
  mul_nonneg (hw _ _) (hw _ _)
theorem vol_nonneg (hw : ∀ a b, 0 ≤ W a b) (i j : n × n) : 0 ≤ vol W i j :=
  mul_nonneg (mul_nonneg (mass_nonneg W hw i) (mass_nonneg W hw j)) (kern_nonneg W hw i j)

theorem rectangle (hw : ∀ a b, 0 ≤ W a b) (v : n × n → ℝ) :
    0 ≤ box W (fun i j => v i * v j) + (1/3:ℝ) * box W (fun i _ => (v i)^2) := by
  let sqr := fun i j => (v i+v j-v (sw i j)-v (sw j i))^2
  let row := fun i j => (v i+v (sw j i)) * (v (sw i j)+v j)
  let col := fun i j => (v i+v (sw i j)) * (v (sw j i)+v j)
  have hs : 0 ≤ box W sqr := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (vol_nonneg W hw i j) (sq_nonneg _)
  have hr : 0 ≤ box W row := rectRow W v
  have hc : 0 ≤ box W col := rectCol W v
  let A := fun (i : n × n) (_ : n × n) => (v i)^2
  let B := fun (i : n × n) (j : n × n) => v i * v j
  have ident : box W sqr + 2 * box W row + 2 * box W col =
      box W A + box W (fun i j => A j i) +
      box W (fun i j => A (sw i j) (sw j i)) +
      box W (fun i j => A (sw j i) (sw i j)) +
      6 * box W B + 6 * box W (fun i j => B (sw i j) (sw j i)) := by
    simp only [← box_const,← box_add]
    congr 1
    funext i j
    dsimp only [A,B,sqr,row,col]
    ring
  rw [flip W A,switch W A,switch W (fun i j => A j i),flip W A,switch W B] at ident
  change 0 ≤ box W B + (1/3:ℝ) * box W A
  linarith only [hs,hr,hc,ident]

theorem op_herm : (op W).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [op,kern]
  ring

theorem deg_nonneg (hw : ∀ a b, 0 ≤ W a b) (i : n × n) : 0 ≤ deg W i :=
  sum_nonneg (fun j _ => mul_nonneg (kern_nonneg W hw i j) (mass_nonneg W hw j))

theorem scale_mass (hw : ∀ a b, 0 ≤ W a b) (i : n × n) (x : ℝ) :
    mass W i * (x / √(mass W i)) = √(mass W i)*x := by
  have h := mass_nonneg W hw i
  rcases h.eq_or_lt with h0|h0
  · simp [← h0]
  · rw [← mul_div_assoc]
    exact (div_eq_iff (Real.sqrt_pos.mpr h0).ne').mpr (by rw [mul_right_comm,Real.mul_self_sqrt h])

theorem diag_cost (hw : ∀ a b, 0 ≤ W a b) (i : n × n) (x : ℝ) :
    mass W i * (x / √(mass W i))^2 ≤ x^2 := by
  rcases (mass_nonneg W hw i).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact sq_nonneg _
  · rw [div_pow,Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne']

theorem op_apply (hw : ∀ a b, 0 ≤ W a b) (v : n × n → ℝ) :
    box W (fun i j => (v i / √(mass W i)) * (v j / √(mass W j))) =
    star v ⬝ᵥ (op W *ᵥ v) := by
  simp only [box,dotProduct,mulVec,Pi.star_apply,star_trivial,mul_sum,op,of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold vol
  rw [show mass W i * mass W j * kern W i j * (v i / √(mass W i) * (v j / √(mass W j))) =
      (mass W i * (v i / √(mass W i)))*(mass W j * (v j / √(mass W j)))*kern W i j by ring,
      scale_mass W hw,scale_mass W hw]
  ring

variable [DecidableEq n]
theorem S_psd (hw : ∀ a b, 0 ≤ W a b) : (S W).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    have h : op W j i = op W i j := by simpa using (op_herm W).apply i j
    by_cases e : i=j
    · subst j; simp
    · simp [S,h,e,Ne.symm e]
  intro v
  have h := rectangle W hw (fun i => v i / √(mass W i))
  rw [op_apply W hw] at h
  unfold S
  rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec]
  refine h.trans (add_le_add_right ?_ _)
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_trivial,
    Matrix.mulVec_diagonal,box,deg,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have m := mul_le_mul_of_nonneg_left (diag_cost W hw i (v i))
      (mul_nonneg (show 0 ≤ (1/3:ℝ) by norm_num) (mul_nonneg (mass_nonneg W hw j) (kern_nonneg W hw i j)))
  unfold vol
  linarith only [m]

#print axioms rectangle
#print axioms S_psd

section C4
variable {ι : Type*} [Fintype ι]
lemma cauchyMean (p f : ι → ℝ) (h : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    (∑ i, p i * f i)^2 ≤ ∑ i, p i * (f i)^2 := by
  let m := ∑ i, p i * f i
  have hn : 0 ≤ ∑ i, (p i * (f i)^2 - 2*m*(p i * f i) + m^2*p i) := by
    apply sum_nonneg
    intro i _
    nlinarith only [mul_nonneg (h i) (sq_nonneg (f i-m))]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,h1] at hn
  dsimp only [m] at hn
  linarith only [hn]

omit [DecidableEq n] in
lemma c4 (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ a, ∑ b, p a * q b * W a b)^4 ≤
    ∑ a, ∑ b, ∑ c, ∑ d, (p a * q b * p c * q d) * (W a b * W c b * W a d * W c d) := by
  let f := fun b => ∑ a, p a * W a b
  let g := fun r : n × n => ∑ b, q b * (W r.1 b * W r.2 b)
  let s := fun r : n × n => p r.1 * p r.2
  have es : ∑ r, s r = 1 := by
    simp only [s,Fintype.sum_prod_type,←mul_sum,hp1,mul_one]
  have h1 := cauchyMean q f hq hq1
  have h2 := cauchyMean s g (fun r => mul_nonneg (hp r.1) (hp r.2)) es
  have e0 : (∑ a, ∑ b, p a * q b * W a b) = ∑ b, q b * f b := by
    rw [sum_comm]
    simp only [f,mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have e1 : (∑ b, q b * (f b)^2) = ∑ r, s r * g r := by
    simp only [s,g,f,Fintype.sum_prod_type,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [e0,show 4=2*2 by rfl,pow_mul]
  rw [e1] at h1
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (h2.trans_eq ?_)
  simp only [s,g,Fintype.sum_prod_type,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem cube (hw : ∀ a b, 0 ≤ W a b) (i : n × n) :
    (op W ^ 3) i i = mass W i * (∑ j, ∑ k,
      mass W j * mass W k * kern W i j * kern W j k * kern W k i) := by
  rw [pow_succ, sq,Matrix.mul_apply]
  simp only [Matrix.mul_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  simp only [op,of_apply]
  have hi := Real.sq_sqrt (mass_nonneg W hw i)
  have hj := Real.sq_sqrt (mass_nonneg W hw j)
  have hk := Real.sq_sqrt (mass_nonneg W hw k)
  rw [show kern W i k = kern W k i by simp [kern,mul_comm]]
  rw [show kern W k j = kern W j k by simp [kern,mul_comm]]
  rw [show kern W j i = kern W i j by simp [kern,mul_comm]]
  have aux (a b c x y z : ℝ) :
      a*b*x*(b*c*y)*(c*a*z) = a^2*(c^2*b^2*z*y*x) := by ring
  rw [aux,hi,hj,hk]

variable [Nonempty n]
theorem localC4 (hw : ∀ a b, 0 ≤ W a b)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ)) (i : n × n) :
    mass W i * (deg W i)^4 ≤ (op W^3) i i := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun a => W a i.2 / N
  let q := fun b => W i.1 b / N
  have hp : ∀ a, 0 ≤ p a := fun a => div_nonneg (hw _ _) hN.le
  have hq : ∀ b, 0 ≤ q b := fun b => div_nonneg (hw _ _) hN.le
  have hp1 : ∑ a, p a = 1 := by simp only [p,← sum_div,col]; exact div_self hN.ne'
  have hq1 : ∑ b, q b = 1 := by simp only [q,← sum_div,row]; exact div_self hN.ne'
  have e1 : deg W i = ∑ a, ∑ b, p a * q b * W a b := by
    simp only [deg,Fintype.sum_prod_type,kern,mass,p,q,N]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [cube W hw,e1]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg W hw i)
  refine (c4 W p q hp hq hp1 hq1).trans_eq ?_
  simp only [Fintype.sum_prod_type,kern,mass,p,q,N]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))
#print axioms localC4
end C4
end G12.Rect
