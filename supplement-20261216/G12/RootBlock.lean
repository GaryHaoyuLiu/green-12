import G12.SliceBase
import G12.ChromTrans
import Mathlib.Data.Real.Sqrt

/-! A sharp-free uniform lower bound for the M10 core after fixing three
consecutive column labels and dropping the common row. The weights may take
any values in [0,1]. No uses of Sidorenko, Fourier or a square-root operation on matrices. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootBlock
open G12.Slice
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private theorem mul3 (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ A) (hbb : b ≤ B)
    (hc : 0 ≤ c) (hcc : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul hab hbb hb (ha.trans hab)) hcc hc
    (mul_nonneg (ha.trans hab) (hb.trans hbb))

lemma wcs (w b : J → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (av (fun t => w t * b t)) ^ 2 ≤ av w * av (fun t => w t * b t ^ 2) := by
  have h := cs (fun t => Real.sqrt (w t)) (fun t => Real.sqrt (w t) * b t)
  rw [show (av fun i => Real.sqrt (w i) * (Real.sqrt (w i) * b i)) =
      av (fun i => w i * b i) from cong fun i => by rw [← mul_assoc, ← sq, Real.sq_sqrt (hw i)],
    show (av fun i => Real.sqrt (w i)^2) = av w from cong fun i => Real.sq_sqrt (hw i),
    show (av fun i => (Real.sqrt (w i)* b i)^2) =
      av (fun i => w i * b i^2) from cong fun i => by rw [mul_pow, Real.sq_sqrt (hw i)]] at h
  exact h

def pair (w : I → J → ℝ) (u v : J) := av fun x => w x u * w x v
def Q (w : I → J → ℝ) (u v t : J) := av fun x => w x u * w x v * w x t

def core (w : I → J → ℝ) (p0 p1 p2 : J) : ℝ :=
  av fun v => av fun t =>
      Q w p1 p2 v * Q w p0 p1 t * (Q w p2 v t * Q w p0 v t)

theorem core_ge (w : I → J → ℝ) (q : ℝ)
    (hw : ∀ x j, 0 ≤ w x j) (hw1 : ∀ x j, w x j ≤ 1)
    (hrow : ∀ x, (av fun j => w x j) = q) (hcol : ∀ j, (av fun x => w x j) = q)
    (hq : 1 / 2 < q) (p0 p1 p2 : J) :
    (2*q-1)^8 ≤ q^2 * core w p0 p1 p2 := by
  let τ := 2*q-1
  have hτ : 0 < τ := by dsimp [τ]; linarith only [hq]
  let P := pair w p1 p2
  let R := pair w p0 p1
  let D := pair w p0 p2
  let F := Q w p1 p2
  let H := Q w p0 p1
  let b (v t : J) := av fun x => (w x p0 * w x p2) * (w x v * w x t)
  have Qnn (u v t : J) : 0 ≤ Q w u v t :=
    nn fun x => mul_nonneg (mul_nonneg (hw ..) (hw ..)) (hw ..)
  have hcp (u v : J) : τ ≤ pair w u v := by
    calc
      _ = av (fun x => w x u + w x v - 1) := by rw [minus, plus, hcol, hcol, const]; unfold τ; ring
      _ ≤ _ := mono fun x => by nlinarith only [mul_nonneg (sub_nonneg.mpr (hw1 x u)) (sub_nonneg.mpr (hw1 x v))]
  have hP : τ ≤ P := hcp _ _
  have hR : τ ≤ R := hcp _ _
  have hD : τ ≤ D := hcp _ _
  have hrows (x y : I) : τ ≤ av (fun j => w x j * w y j) := by
    calc
      _ = av (fun j => w x j + w y j - 1) := by rw [minus, plus, hrow, hrow, const]; unfold τ; ring
      _ ≤ _ := mono fun j => by nlinarith only [mul_nonneg (sub_nonneg.mpr (hw1 x j)) (sub_nonneg.mpr (hw1 y j))]
  have qavg (u v : J) : av (Q w u v) = q * pair w u v := by
    unfold Q pair
    rw [G12.Slice.comm]
    simp only [left, hrow, right, mul_comm q]
  have xb (u v : J) (x : I) :
      τ * pair w u v ≤ av (fun j => Q w u v j * w x j) := by
    unfold pair Q
    rw [← left]
    conv_rhs => simp only [← right]; rw [G12.Slice.comm]
    apply mono; intro y
    have hm : τ * (w y u * w y v) ≤ (av fun j => w y j * w x j) * (w y u * w y v) :=
      mul_le_mul_of_nonneg_right (hrows y x) (mul_nonneg (hw ..) (hw ..))
    refine hm.trans_eq ?_
    rw [← right]
    exact cong fun j => by ring
  have hB (v t : J) : 0 ≤ b v t := nn fun x => mul_nonneg
    (mul_nonneg (hw ..) (hw ..)) (mul_nonneg (hw ..) (hw ..))
  have hb2 (v t : J) : b v t ≤ Q w p2 v t := mono fun x => by
    have h := mul_le_mul_of_nonneg_right (hw1 x p0)
      (mul_nonneg (hw x p2) (mul_nonneg (hw x v) (hw x t)))
    linarith only [show w x p0 * w x p2 * (w x v * w x t) ≤ w x p2 * w x v * w x t by
      calc
        _ = w x p0 * (w x p2 * (w x v * w x t)) := by ring
        _ ≤ 1 * (w x p2 * (w x v * w x t)) := h
        _ = _ := by ring]
  have hb0 (v t : J) : b v t ≤ Q w p0 v t := mono fun x => by
    have h := mul_le_mul_of_nonneg_right (hw1 x p2)
      (mul_nonneg (hw x p0) (mul_nonneg (hw x v) (hw x t)))
    calc
      _ = w x p2 * (w x p0 * (w x v * w x t)) := by ring
      _ ≤ 1 * (w x p0 * (w x v * w x t)) := h
      _ = _ := by ring
  let W : J × J → ℝ := fun p => F p.1 * H p.2
  let B : J × J → ℝ := fun p => b p.1 p.2
  have Wnn (p : J × J) : 0 ≤ W p := mul_nonneg (Qnn ..) (Qnn ..)
  have sumW : av W = q^2 * (P * R) := by
    rw [G12.Chrom.avAB]
    unfold W F H P R
    rw [factor, qavg, qavg]
    ring
  have Bw : (av fun p => W p * (B p)^2) ≤ core w p0 p1 p2 := by
    rw [G12.Chrom.avAB]
    exact mono fun v => mono fun t =>
      mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul (hb2 v t) (hb0 v t) (hB ..) (Qnn ..))
        (Wnn (v,t))
  have sumWB : (av fun p => W p * B p) =
      av (fun x => (w x p0 * w x p2) *
        ((av fun v => F v * w x v) * (av fun t => H t * w x t))) := by
    rw [G12.Chrom.avAB]
    conv_lhs => simp only [W,B,b,← left]
    let u (x : I) (v t : J) := F v * H t * ((w x p0 * w x p2) * (w x v * w x t))
    change (av fun v => av fun t => av fun x => u x v t) = _
    rw [show (av fun v => av fun t => av fun x => u x v t) =
        av (fun v => av fun x => av fun t => u x v t) from cong fun v => G12.Slice.comm _]
    rw [G12.Slice.comm]
    apply cong; intro x
    simp only [u]
    rw [show (av fun v => av fun t => (F v * H t) *
        ((w x p0 * w x p2) * (w x v * w x t))) =
        av (fun v => av fun t => (w x p0 * w x p2) *
        ((F v * w x v) * (H t * w x t))) from
      cong fun v => cong fun t => by ring]
    simp only [left, right]
  have lb : D * ((τ * P) * (τ * R)) ≤ av (fun p => W p * B p) := by
    rw [sumWB]
    unfold D pair
    rw [← right]
    apply mono; intro x
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw ..) (hw ..))
    exact mul_le_mul (xb p1 p2 x) (xb p0 p1 x)
      (mul_nonneg hτ.le (hτ.le.trans hR))
      (nn fun t => mul_nonneg (Qnn ..) (hw ..))
  have lbpos : 0 ≤ D * ((τ * P) * (τ * R)) :=
    mul_nonneg (hτ.le.trans hD) (mul_nonneg
      (mul_nonneg hτ.le (hτ.le.trans hP)) (mul_nonneg hτ.le (hτ.le.trans hR)))
  have sqb := (pow_le_pow_left₀ lbpos lb 2).trans (wcs W B Wnn)
  have big := sqb.trans (mul_le_mul_of_nonneg_left Bw (nn Wnn))
  rw [sumW] at big
  have big' : (D^2 * τ^4 * (P * R)) * (P * R) ≤ (q^2 * core w p0 p1 p2) * (P * R) := by
    convert big using 1 <;> ring
  have mp := le_of_mul_le_mul_right big' (mul_pos (hτ.trans_le hP) (hτ.trans_le hR))
  calc
    (2*q-1)^8 = τ^2 * τ^4 * (τ * τ) := by unfold τ; ring
    _ ≤ D^2 * τ^4 * (P * R) := by
      exact mul3 _ _ _ _ _ _ (sq_nonneg _) (pow_nonneg hτ.le _)
        (pow_le_pow_left₀ hτ.le hD 2) le_rfl (mul_nonneg hτ.le hτ.le)
        (mul_le_mul hP hR hτ.le (hτ.le.trans hP))
    _ ≤ _ := mp

#print axioms core_ge
end G12.RootBlock

