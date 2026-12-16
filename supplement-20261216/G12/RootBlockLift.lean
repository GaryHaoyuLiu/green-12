import G12.RootBlock
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace G12.RootBlock
open G12.Slice Finset
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [Nonempty I] [Nonempty J] [Nonempty A] [Nonempty B]

def ratio (A I : Type) [Fintype A] [Fintype I] : ℝ := Fintype.card A / (Fintype.card I : ℝ)
lemma ratio_nonneg : 0 ≤ ratio A I := div_nonneg (by positivity) (by positivity)
lemma av_restrict (e : A ↪ I) (u : I → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ratio A I * av (u ∘ e) ≤ av u := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have hI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold ratio av
  simp only [Fintype.expect_eq_sum_div_card]
  rw [show ((Fintype.card A : ℝ) / Fintype.card I) *
      ((∑ x : A, (u ∘ e) x) / Fintype.card A) = (∑ x : A, (u ∘ e) x) / Fintype.card I by
    field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ x : A, u (e x)) ≤ _
  rw [← Finset.sum_map (s:=univ) (e:=e)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu i)

def restrict (w : I → J → ℝ) (ei : A ↪ I) (ej : B ↪ J) (x : A) (y : B) : ℝ :=
  w (ei x) (ej y)

lemma Qnn (w : I → J → ℝ) (hw : ∀ x j, 0 ≤ w x j) (a b c : J) :
    0 ≤ Q w a b c := nn fun x => mul_nonneg (mul_nonneg (hw ..) (hw ..)) (hw ..)

lemma core_nn (w : I → J → ℝ) (hw : ∀ x j, 0 ≤ w x j) (a b c : J) :
    0 ≤ core w a b c := nn fun v => nn fun t => mul_nonneg
      (mul_nonneg (Qnn w hw _ _ _) (Qnn w hw _ _ _))
      (mul_nonneg (Qnn w hw _ _ _) (Qnn w hw _ _ _))

lemma Q_restrict (w : I → J → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (ei : A ↪ I) (ej : B ↪ J) (p0 p1 p2 : B) :
    ratio A I * Q (restrict w ei ej) p0 p1 p2 ≤ Q w (ej p0) (ej p1) (ej p2) :=
  av_restrict ei (fun x => w x (ej p0) * w x (ej p1) * w x (ej p2))
    fun x => mul_nonneg (mul_nonneg (hw ..) (hw ..)) (hw ..)

lemma core_mono (w g : I → J → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hwg : ∀ x y, w x y ≤ g x y) (p0 p1 p2 : J) :
    core w p0 p1 p2 ≤ core g p0 p1 p2 := by
  have qmono (a b c : J) : Q w a b c ≤ Q g a b c :=
    mono fun x => mul_le_mul
      (mul_le_mul (hwg x a) (hwg x b) (hw ..) ((hw ..).trans (hwg x a)))
      (hwg x c) (hw ..) (mul_nonneg ((hw ..).trans (hwg x a)) ((hw ..).trans (hwg x b)))
  unfold core
  apply mono; intro v
  apply mono; intro t
  exact mul_le_mul (mul_le_mul (qmono ..) (qmono ..) (Qnn w hw ..)
    ((Qnn w hw ..).trans (qmono ..)))
    (mul_le_mul (qmono ..) (qmono ..) (Qnn w hw ..) ((Qnn w hw ..).trans (qmono ..)))
    (mul_nonneg (Qnn w hw ..) (Qnn w hw ..))
    (mul_nonneg ((Qnn w hw ..).trans (qmono ..)) ((Qnn w hw ..).trans (qmono ..)))

lemma core_scale (w : I → J → ℝ) (a : ℝ) (p0 p1 p2 : J) :
    core (fun i j => a * w i j) p0 p1 p2 = a^12 * core w p0 p1 p2 := by
  have scaleQ (b c d : J) : Q (fun i j => a * w i j) b c d = a^3 * Q w b c d := by
    unfold Q
    rw [← left]
    exact cong fun i => by ring
  simp only [core, scaleQ]
  rw [← left]
  apply cong; intro v
  rw [← left]
  exact cong fun t => by ring

lemma core_restrict (w : I → J → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (ei : A ↪ I) (ej : B ↪ J) (p0 p1 p2 : B) :
    ratio A I ^ 4 * ratio B J ^ 2 * core (restrict w ei ej) p0 p1 p2 ≤
      core w (ej p0) (ej p1) (ej p2) := by
  let AA := ratio A I
  let BB := ratio B J
  let qa := Q (restrict w ei ej)
  let qi := Q w
  let g (v t : J) :=
    qi (ej p1) (ej p2) v * qi (ej p0) (ej p1) t * (qi (ej p2) v t * qi (ej p0) v t)
  let gg (v t : B) :=
    qa p1 p2 v * qa p0 p1 t * (qa p2 v t * qa p0 v t)
  have gn (v t : J) : 0 ≤ g v t :=
    mul_nonneg (mul_nonneg (Qnn w hw ..) (Qnn w hw ..)) (mul_nonneg (Qnn w hw ..) (Qnn w hw ..))
  have an (p q r : B) : 0 ≤ AA * qa p q r :=
    mul_nonneg ratio_nonneg (Qnn _ (fun x y => hw (ei x) (ej y)) ..)
  have bound (p q r : B) : AA * qa p q r ≤ qi (ej p) (ej q) (ej r) :=
    Q_restrict w hw ei ej p q r
  have monoBG (v t : B) : AA^4 * gg v t ≤ g (ej v) (ej t) := by
    simpa only [show AA^4 * gg v t =
      (AA*qa p1 p2 v)*(AA*qa p0 p1 t)*((AA*qa p2 v t)*(AA*qa p0 v t)) from by unfold gg; ring]
       using mul_le_mul (mul_le_mul (bound p1 p2 v) (bound p0 p1 t) (an ..) (Qnn w hw ..))
        (mul_le_mul (bound p2 v t) (bound p0 v t) (an ..) (Qnn w hw ..))
        (mul_nonneg (an ..) (an ..)) (mul_nonneg (Qnn w hw ..) (Qnn w hw ..))
  have both :
      BB^2 * (av fun (v : B) => av fun (t : B) => g (ej v) (ej t)) ≤ av (fun v => av fun t => g v t) := by
    rw [sq, mul_assoc,← left]
    have hr := av_restrict ej (fun v => av fun t => g v t) (fun v => nn (gn v))
    refine le_trans ?_ hr
    exact mul_le_mul_of_nonneg_left (mono fun v => av_restrict ej (g (ej v)) (gn (ej v))) ratio_nonneg
  change AA^4 * BB^2 * (av fun v => av fun t => gg v t) ≤ av (fun v => av fun t => g v t)
  rw [mul_comm (AA^4) (BB^2), mul_assoc,← left]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) both
  apply mono; intro v; rw [← left]
  exact mono (monoBG v)

def Rooted (w : I → J → ℝ) (u : J → ℝ) (j : Fin 3) (p : J) : ℝ :=
  av fun a => av fun b => u a * u b *
    (if j=0 then core w p a b else if j=1 then core w a p b else core w a b p)

theorem rooted_block (w : I → J → ℝ) (u : J → ℝ) (j : Fin 3)
    (ei : A ↪ I) (ej : B ↪ J) (p : B) (b : A → B → ℝ) (q s : ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hu : ∀ y, 0 ≤ u y)
    (hb : ∀ x y, 0 ≤ b x y) (hb1 : ∀ x y, b x y ≤ 1)
    (hrow : ∀ x, (av fun y => b x y) = q) (hcol : ∀ y, (av fun x => b x y) = q)
    (hq : 1/2 < q) (hs : 0 ≤ s) (dom : ∀ x y, s*b x y ≤ restrict w ei ej x y) :
    ratio A I ^ 4 * ratio B J ^ 4 * s^12 * (2*q-1)^8 * (av fun y => u (ej y))^2 ≤
      q^2 * Rooted w u j (ej p) := by
  let AA := ratio A I
  let BB := ratio B J
  let R := fun a c => if j=0 then core w (ej p) a c
      else if j=1 then core w a (ej p) c else core w a c (ej p)
  let ff := fun a c => u a * u c * R a c
  have ffn (a c : J) : 0 ≤ ff a c := mul_nonneg (mul_nonneg (hu ..) (hu ..)) (by
    unfold R
    split
    · exact core_nn w hw ..
    · split <;> exact core_nn w hw ..)
  have H (p0 p1 p2 : B) :
      AA ^ 4 * BB ^ 2 * s^12 * (2*q-1)^8 ≤ q^2 * core w (ej p0) (ej p1) (ej p2) := by
    have t := core_ge b q hb hb1 hrow hcol hq p0 p1 p2
    have m := core_mono (fun i y => s * b i y) (restrict w ei ej)
      (fun i y => mul_nonneg hs (hb ..)) dom p0 p1 p2
    rw [core_scale] at m
    have r := core_restrict w hw ei ej p0 p1 p2
    have hAB : 0 ≤ AA ^ 4 * BB^2 :=
      mul_nonneg (pow_nonneg ratio_nonneg _) (pow_nonneg ratio_nonneg _)
    calc
      _ ≤ AA^4 * BB^2 * s^12 * (q^2 * core b p0 p1 p2) :=
        mul_le_mul_of_nonneg_left t (mul_nonneg hAB (pow_nonneg hs _))
      _ = q^2 * ((AA^4 * BB^2) * (s^12 * core b p0 p1 p2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left m hAB).trans r) (sq_nonneg _)
  have Hor (a c : B) :
      AA ^ 4 * BB ^ 2 * s^12 * (2*q-1)^8 ≤ q^2 * R (ej a) (ej c) := by
    unfold R
    split
    · apply H
    · split <;> apply H
  have restriction : BB^2 * (av fun (a : B) => av fun (c : B) => ff (ej a) (ej c)) ≤
      Rooted w u j (ej p) := by
    change _ ≤ av (fun a => av fun c => ff a c)
    rw [sq, mul_assoc,← left]
    have hr := av_restrict ej (fun a => av fun c => ff a c) (fun a => nn (ffn a))
    refine le_trans ?_ hr
    exact mul_le_mul_of_nonneg_left (mono fun a => av_restrict ej (ff (ej a)) (ffn (ej a))) ratio_nonneg
  calc
    _ = BB^2 * (av fun a : B => av fun c : B =>
          (u (ej a) * u (ej c)) * (AA^4 * BB^2 * s^12 * (2*q-1)^8)) := by
      simp only [right, factor]
      unfold AA BB
      ring
    _ ≤ BB^2 * (av fun a : B => av fun c : B => q^2 * ff (ej a) (ej c)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mono fun a => mono fun c => (mul_le_mul_of_nonneg_left (Hor a c)
        (mul_nonneg (hu ..) (hu ..))).trans_eq (by unfold ff; ring)
    _ ≤ _ := by
      simp only [left]
      convert mul_le_mul_of_nonneg_left restriction (sq_nonneg q) using 1
      ring

#print axioms core_restrict
#print axioms rooted_block
end G12.RootBlock

