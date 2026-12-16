import G12.Moment480
import G12.Upper
import G12.Count

noncomputable section
namespace G12.Rect
open Finset Matrix
variable {n : Type*} [Fintype n]
lemma centered (p f : n → ℝ) (hp1 : ∑ a, p a=1) (x : ℝ) :
    (∑ a, p a*(f a-x)^2) = (∑ a, p a*(f a)^2)-2*x*(∑ a, p a * f a)+x^2 := by
  rw [show (∑ a, p a*(f a)^2)-2*x*(∑ a, p a * f a)+x^2 =
    (∑ a, p a*(f a)^2)-2*x*(∑ a, p a * f a)+x^2*(∑ a, p a) by rw [hp1,mul_one]]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma keepOne (p f : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ a, p a=1) (a : n)
    (m : ℝ) (hm : ∑ i, p i*f i=m) :
    m^2+p a*(f a-m)^2 ≤ ∑ i, p i*(f i)^2 := by
  have h : p a*(f a-m)^2 ≤ ∑ i, p i*(f i-m)^2 :=
    single_le_sum (f := fun i => p i*(f i-m)^2) (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (mem_univ a)
  rw [centered p f hp1 m,hm] at h
  linarith

lemma keepCross (p : n → ℝ) (f : n × n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (sym : ∀ i j, f (i,j)=f (j,i)) (a : n) :
    2*p a*(∑ i, p i*(f (a,i))^2) - p a^2*(f (a,a))^2 ≤
      ∑ r : n × n, p r.1*p r.2*(f r)^2 := by
  classical
  let w := fun i j => p i*p j*(f (i,j))^2
  have le : (∑ i, ∑ j, ((if i=a then w i j else 0) + (if j=a then w i j else 0)
      - (if i=a then (if j=a then w i j else 0) else 0))) ≤ (∑ i, ∑ j, w i j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have nn : 0 ≤ w i j := mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
    by_cases hi : i=a <;> by_cases hj : j=a <;> simp [hi,hj]; exact nn
  have s : (∑ i, w i a) = ∑ i, w a i := by
    exact sum_congr rfl fun i _ => by unfold w; rw [sym i a,mul_comm (p i)]
  simp only [sum_sub_distrib,sum_add_distrib,←ite_sum_zero,sum_ite_eq',mem_univ,if_true] at le
  rw [s] at le
  simp only [w,mul_assoc,←mul_sum] at le
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← mul_sum]
  linarith only [le]

lemma starBound (p q : n → ℝ) (f : n → ℝ) (g : n × n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) (a b : n) (C h : ℝ)
    (ha : p a = q b) (hf : f b=C) (hg : g (a,a)=C^2)
    (sym : ∀ i j, g (i,j)=g (j,i))
    (hf1 : ∑ i, q i*f i=h)
    (hg1 : ∑ i, p i*g (a,i)=C*h)
    (hgf : (∑ i, q i*(f i)^2) = ∑ r : n × n, p r.1*p r.2*g r) :
    h^4+(4*p a-2*p a^2)*h^2*(C-h)^2+p a^2*(C-h)^4 ≤
      ∑ r : n × n, p r.1*p r.2*(g r)^2 := by
  have es : ∑ r : n × n, p r.1*p r.2 = 1 := by
    simp only [Fintype.sum_prod_type,←mul_sum,hp1,mul_one]
  have std := keepOne q f hq hq1 b h hf1
  rw [hf,←ha,hgf] at std
  have hs := keepOne p (fun i => g (a,i)) hp hp1 a (C*h) hg1
  dsimp only at hs
  rw [hg] at hs
  have hr := keepCross p (fun r => g r-h^2) hp (fun i j => congrArg (fun x : ℝ => x-h^2) (sym i j)) a
  try dsimp only at hr
  rw [centered p (fun i => g (a,i)) hp1,centered _ g es] at hr
  try dsimp only at hr
  rw [hg,hg1] at hr
  nlinarith only [hr,mul_le_mul_of_nonneg_left hs (hp a),
    mul_le_mul_of_nonneg_left std (sq_nonneg h)]

variable (W : n → n → ℝ)
set_option maxHeartbeats 600000 in
lemma c4plus (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (a₀ b₀ : n) (C : ℝ) (ha : p a₀ = q b₀)
    (hw1 : ∀ i, p i * W i b₀ = p i * C)
    (hw2 : ∀ i, q i * W a₀ i = q i * C)
    (hc : 7 ≤ C) (hN : C ≤ 480*p a₀) (h : ℝ)
    (eh : h = ∑ a, ∑ b, p a * q b * W a b) :
    4*h^4-125/4*h^2 ≤ 9*(∑ a, ∑ b, ∑ c, ∑ d,
      (p a * q b * p c * q d) * (W a b * W c b * W a d * W c d)) - C^2*h^2 := by
  let f := fun b => ∑ a, p a * W a b
  let g := fun r : n × n => ∑ b, q b * (W r.1 b * W r.2 b)
  let s := fun r : n × n => p r.1 * p r.2
  have es : ∑ r, s r = 1 := by
    simp only [s,Fintype.sum_prod_type,←mul_sum,hp1,mul_one]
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
  have hf : f b₀=C := by simp only [f,hw1,←sum_mul,hp1,one_mul]
  have gr : ∀ i, g (a₀,i)= C * (∑ b, q b * W i b) := by
    intro i
    simp only [g,mul_sum,← mul_assoc,hw2]
    exact sum_congr rfl fun _ _ => by ring
  have hg : g (a₀,a₀)=C^2 := by rw [gr]; simp only [hw2,←sum_mul,hq1,one_mul,sq]
  have gs : ∀ i j, g (i,j)=g (j,i) := by
    intro i j
    simp only [g,mul_comm (W i _)]
  have hg1 : ∑ i, p i*g (a₀,i)=C*h := by
    rw [eh]
    simp only [gr,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hp0 : p a₀ ≤ 1 := (single_le_sum (f:=p) (fun i _ => hp i) (mem_univ a₀)).trans_eq hp1
  apply M480.point C h (p a₀) _ hc hp0 hN
  refine (starBound p q f g hp hq hp1 hq1 a₀ b₀ C h ha hf hg gs (eh.trans e0).symm hg1 e1).trans_eq ?_
  simp only [g,Fintype.sum_prod_type,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

variable [Nonempty n] (C : ℝ)
lemma hostSharp (hw : ∀ a b, 0 ≤ W a b) (binary : ∀ a b, W a b = 0 ∨ W a b = C)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ))
    (hc : 7 ≤ C) (hsize : (Fintype.card n : ℝ) ≤ 480)
    (i : n × n) (hi : W i.1 i.2 = C) :
    4*(deg W i)^4-125/4*(deg W i)^2 ≤
    9*(∑ j, ∑ k, mass W j * mass W k * kern W i j * kern W j k * kern W k i) - C^2*(deg W i)^2 := by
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
  have ha : p i.1 = q i.2 := rfl
  have hw1 : ∀ a, p a * W a i.2 = p a * C := by
    intro a
    rcases binary a i.2 with hz|hz <;> simp [p,hz]
  have hw2 : ∀ b, q b * W i.1 b = q b * C := by
    intro b
    rcases binary i.1 b with hz|hz <;> simp [q,hz]
  have hb : C ≤ 480*p i.1 := by
    unfold p
    rw [hi,←mul_div_assoc,le_div_iff₀ hN,mul_comm C]
    exact mul_le_mul_of_nonneg_right hsize (by linarith)
  refine (c4plus W p q hp hq hp1 hq1 i.1 i.2 C ha hw1 hw2 hc hb _ e1).trans_eq ?_
  congr 2
  simp only [Fintype.sum_prod_type,kern,mass,p,q,N]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))

theorem global480 (binary : ∀ a b, W a b = 0 ∨ W a b = C)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ))
    (hc : 7 ≤ C) (hsize : (Fintype.card n : ℝ) ≤ 480) : 43/40 ≤ mom W 1 := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun (_ : n) => 1/N
  let r := fun a c => ∑ b, p b*(W a b*W c b)
  have hp : ∀ a, 0 ≤ p a := fun _ => by unfold p; positivity
  have hp1 : ∑ i, p i = 1 := by
    simp only [p,sum_const,card_univ,nsmul_eq_mul]
    change N*(1/N) = 1
    field_simp
  have rd : ∀ a, r a a = C := by
    intro a
    have eq (b : n) : W a b*W a b=W a b*C := by rcases binary a b with h|h <;> simp [h]
    simp only [r,p,eq,←mul_sum,←sum_mul,row]
    change 1/N*(N*C)=C
    field_simp
  have re : ∀ a, ∑ c, p c*r a c = 1 := by
    intro a
    simp only [p,r,←mul_sum]
    rw [sum_comm]
    simp only [←mul_sum,col,←sum_mul,row]
    change 1/N*(1/N*(N*N))=1
    field_simp
  have lb (a : n) : 43/40 ≤ ∑ c, p c*(r a c)^2 := by
    have hv := keepOne p (r a) hp hp1 a 1 (re a)
    rw [rd] at hv
    refine le_trans ?_ hv
    unfold p
    rw [←sub_le_iff_le_add',one_div,inv_mul_eq_div,le_div_iff₀ hN]
    change N ≤ 480 at hsize
    nlinarith
  calc
    _ = ∑ a, p a*(43/40) := by rw [←sum_mul,hp1,one_mul]
    _ ≤ ∑ a, p a*(∑ c, p c*(r a c)^2) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (lb a) (hp a)
    _ = _ := by
      simp only [r,p,mom,deg,mass,kern,Fintype.sum_prod_type,pow_one,sq,sum_mul,mul_sum,N]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq n]
theorem diag480 (hw : ∀ a b, 0 ≤ W a b) (binary : ∀ a b, W a b = 0 ∨ W a b = C)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ))
    (hc : 7 ≤ C) (hsize : (Fintype.card n : ℝ) ≤ 480) :
    4*mom W 6 - 125/4*mom W 4 ≤ 9*((diagonal (deg W))^2*(op W)^3).trace - C^2*mom W 4 := by
  simp only [Matrix.trace,diag_apply,Matrix.diagonal_pow,Matrix.diagonal_mul,Pi.pow_apply,mom,
    mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [cube W hw]
  rcases binary i.1 i.2 with hi|hi
  · simp [mass,hi]
  have h := hostSharp W C hw binary row col hc hsize i hi
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (mass_nonneg W hw i) (sq_nonneg (deg W i)))]

theorem tr480 (binary : ∀ a b, W a b = 0 ∨ W a b = C)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ))
    (hc : 7 ≤ C) (hsize : (Fintype.card n : ℝ) ≤ 480) : 1 < (op W ^5).trace := by
  have hw : ∀ a b, 0 ≤ W a b := by intro a b; rcases binary a b with h|h <;> linarith
  have hub : ∀ a b, W a b ≤ C := by intro a b; rcases binary a b with h|h <;> linarith
  refine M480.large (mass W) (deg W) (mom W 1) _ (mass_nonneg W hw) (deg_nonneg W hw)
    (totalMass W row) (by simp [mom]) (global480 W C binary row col hc hsize) ?_
  have hd : (diagonal (deg W)).IsHermitian := by simp [IsHermitian]
  have h := test_quad (op W) (diagonal (deg W)) (root W) (rooted W)
    (root_unit W hw row) (root_op W hw) (root_diag W) (S_psd W hw)
    _ _ _ (moments W hw).1 (moments W hw).2 (moment3 W hw)
  rw [trace_test _ _ (op_herm W) hd] at h
  have hv := diag480 W C hw binary row col hc hsize
  have ht := tr_upper_C W C hw hub
  unfold mom at h hv ht ⊢
  linarith only [h,mixedTrace (op W) (deg W) (op_nonneg W hw),hv,ht]

end G12.Rect
#print axioms G12.Rect.tr480

namespace G12.Finite
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem count480 (A : Finset G) (hsize : Fintype.card G ≤ 480)
    (hsparse : 7*A.card ≤ Fintype.card G) :
    A.card^15 ≤ (Fintype.card G)^5 * labelledCount A := by
  by_cases ha : A.Nonempty
  · rw [count_iff A ha,host_trace _ (densNN A)]
    apply le_of_lt
    apply Rect.tr480 (host (dens A)) ((Fintype.card G : ℝ) / A.card) _
      (host_row _ (densMean A ha)) (host_col _ (densMean A ha))
    · rw [le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ha))]
      exact_mod_cast hsparse
    · exact_mod_cast hsize
    · intro a b
      unfold host dens
      split <;> simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

end G12.Finite
#print axioms G12.Finite.count480
