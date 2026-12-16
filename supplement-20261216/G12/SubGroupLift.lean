import G12.SubGroupFibers
import G12.ChromTrans
import G12.EdgeDual
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.SubGroupFibers
open G12.GraphReduction Finset G12.Slice
open scoped Classical
variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]

def dens (w : G → ℝ) : ℝ := av fun p : Grid G => ∏ e, w (lab p e)

def lifted (S : G → AddSubgroup K) (w : G → ℝ) (v : G × K) : ℝ :=
  if v.2 ∈ S v.1 then w v.1 else 0

def projected (S : G → AddSubgroup K) (w : G → ℝ) (x : G) : ℝ :=
  w x * ((Nat.card (S x) : ℝ) / Nat.card K)

lemma indicatorMass {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
    (av (fun i => if P i then (1:ℝ) else 0)) =
      Nat.card {i // P i} / (Nat.card I : ℝ) := by
  unfold av
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma sum_pair (S : G → AddSubgroup K) (w : G → ℝ) :
    av (lifted S w) = av (projected S w) := by
  rw [G12.Chrom.avAB]
  apply cong; intro s
  unfold lifted projected
  rw [← indicatorMass (fun y : K => y ∈ S s), ← left]
  exact cong fun t => by split <;> simp [*]

theorem lift_ge (S : G → AddSubgroup K) (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) :
    dens (projected S w) ≤ dens (lifted S w) := by
  classical
  have eq1 : dens (lifted S w) = av (fun p : Grid G => av fun q : Grid K =>
      ∏ e, lifted S w (lab p e,lab q e)) := by
    unfold dens
    calc
      _ = av (fun r : Grid G × Grid K => ∏ e, lifted S w (lab r.1 e,lab r.2 e)) := by
        apply Fintype.expect_equiv (join (H:=G) (G:=K)).symm
        intro p
        apply prod_congr rfl; intro e _
        have h (r : Grid G × Grid K) : lab (join r) e = (lab r.1 e,lab r.2 e) := rfl
        rw [← h,Equiv.apply_symm_apply]
      _ = _ := G12.Chrom.avAB _
  rw [eq1]
  unfold dens projected
  apply mono; intro p
  let B : E → AddSubgroup K := fun e => S (lab p e)
  let M : ℝ := ∏ e, w (lab p e)
  have Mnn : 0 ≤ M := prod_nonneg fun e _ => hw _
  let good := fun q : Grid K => ∀ e, lab q e ∈ B e
  have eq2 (q : Grid K) : (∏ e, lifted S w (lab p e,lab q e)) =
      M * if good q then (1:ℝ) else 0 := by
    by_cases h : good q
    · rw [if_pos h,mul_one]
      exact prod_congr rfl fun e _ => if_pos (h e)
    · rw [if_neg h,mul_zero]
      have g := h
      unfold good at g
      push Not at g
      obtain ⟨e,he⟩ := g
      exact prod_eq_zero (mem_univ e) (if_neg he)
  simp only [eq2,left,prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ((density B).trans_eq ?_) Mnn
  rw [← indicatorMass good]


/-- Same-mass subgroup fibers are a genuine Green family, independently of
the subgroup positions or whether they have trivial intersections. -/
theorem equal_fibers (S : G → AddSubgroup K) (p : ℝ)
    (eqm : ∀ x, (Nat.card (S x) : ℝ) / Nat.card K = p) :
    av (lifted S (fun _ => 1)) ^ 15 ≤ dens (lifted S (fun _ => 1)) := by
  have w0 (x : G) : 0 ≤ (1:ℝ) := zero_le_one
  have h := lift_ge S (fun _ => 1) w0
  rw [sum_pair]
  have hh : projected S (fun _ => 1) = fun _ => p := by
    funext x
    rw [projected,eqm x,one_mul]
  rw [hh] at h
  rw [hh,const]
  exact le_trans (le_of_eq (by simp [dens,card_univ])) h

def fiberSet (S : G → AddSubgroup K) : Finset (G × K) :=
  univ.filter fun x => x.2 ∈ S x.1

theorem equal_fibers_green (S : G → AddSubgroup K) (p : ℝ)
    (eqm : ∀ x, (Nat.card (S x) : ℝ) / Nat.card K = p) :
    (fiberSet S).card^15 ≤ Fintype.card (G × K)^5 *
      G12.Finite.labelledCount (fiberSet S) := by
  let A := fiberSet S
  let w := G12.EdgeDual.bits A
  have ew : w = lifted S (fun _ => 1) := by
    funext z
    simp [A,w,fiberSet,G12.EdgeDual.bits,lifted]
  have h := equal_fibers S p eqm
  rw [← ew] at h
  have den : (Fintype.card (G × K):ℝ)^15 * dens w =
      G12.EdgeDual.score (fun _ => w) := by
    unfold dens G12.EdgeDual.score av
    rw [Fintype.expect_eq_sum_div_card, grid_size,Nat.cast_pow]
    field_simp
  have t : (Fintype.card (G × K):ℝ)^15 * (av w)^15 ≤
      G12.EdgeDual.score (fun _ => w) := den ▸ mul_le_mul_of_nonneg_left h (by positivity)
  rw [← mul_pow, av, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _
      (by positivity : (Fintype.card (G × K):ℝ) ≠ 0)] at t
  have sc := G12.EdgeDual.bit_score A
  rw [show (G12.EdgeDual.mix (G12.EdgeDual.bits A) (G12.EdgeDual.bits A)) =
      (fun _ : E => w) from by funext e x; simp [G12.EdgeDual.mix,w]] at sc
  rw [sc,show (∑ x, w x) = A.card from G12.EdgeDual.bit_total A] at t
  exact_mod_cast t

#print axioms equal_fibers_green
#print axioms lift_ge
#print axioms equal_fibers
end G12.SubGroupFibers

