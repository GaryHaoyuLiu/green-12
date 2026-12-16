import G12.RootBlockNine
import G12.SubGroupLift
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
noncomputable section
namespace G12.RootMoment
open G12.GraphReduction G12.Slice G12.RootBlock Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

def overlap (A : Finset G) (s : G) : Finset G := A.filter fun x => x+s ∈ A
abbrev Rows (A : Finset G) (s : G) := Fin 5 → ↥(overlap A s)
abbrev Cols (G : Type) := Fin 3 → G

def shape (s : G) (c : Cols G) : Fin 5 → G := ![0,c 0,s,c 1,c 2]
def kept : Finset E := univ.filter fun e => col e ≠ 0 ∧ col e ≠ 2
def good (A : Finset G) (s : G) (p : Rows A s × Cols G) : Prop :=
  ∀ e ∈ kept, (p.1 e.1 : G) + shape s p.2 (col e) ∈ A
abbrev Visible (A : Finset G) (s : G) := {p : Rows A s × Cols G // good A s p}

def wires (A : Finset G) (g : G) (s : G) (p : Visible A s) : Grid G :=
  (fun i => (p.val.1 i : G)-g, fun i => shape s p.val.2 i + g)

lemma lab_wires (A : Finset G) (g s : G) (p : Visible A s) (e : E) :
    lab (wires A g s p) e = (p.val.1 e.1 : G) + shape s p.val.2 (col e) := by
  unfold lab wires
  simp only
  abel

lemma wires_valid (A : Finset G) (g s : G) (p : Visible A s) : valid A (wires A g s p) := by
  intro e
  rw [lab_wires]
  have pr := (mem_filter.mp (p.val.1 e.1).property)
  by_cases h0 : col e = 0
  · simpa [h0,shape] using pr.1
  by_cases h2 : col e = 2
  · rw [h2, show (shape s p.val.2 2) = s from rfl]
    exact pr.2
  exact p.property e (mem_filter.mpr ⟨mem_univ _, h0,h2⟩)

def enc (A : Finset G) (p : G × (Σ s : G, Visible A s)) :
    {q : Grid G // valid A q} :=
  ⟨wires A p.1 p.2.1 p.2.2, wires_valid A p.1 p.2.1 p.2.2⟩

lemma enc_inj (A : Finset G) : Function.Injective (enc A) := by
  rintro ⟨a,s,P⟩ ⟨b,t,Q⟩ he
  have H := congrArg Subtype.val he
  change wires A a s P = wires A b t Q at H
  have eqg : a=b := by
    have h := congrArg (fun q : Grid G => q.2 0) H
    simpa [wires,shape] using h
  subst b
  have eqs : s=t := by
    have h := congrArg (fun q : Grid G => q.2 2) H
    change s+a=t+a at h
    exact add_right_cancel h
  subst t
  have eqr : P.val.1=Q.val.1 := by
    funext i
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg (fun q : Grid G => q.1 i) H)
  have eqc : P.val.2=Q.val.2 := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 1) H)
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 3) H)
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 4) H)
  have eqP : P=Q := Subtype.ext (Prod.ext eqr eqc)
  subst Q
  rfl

lemma sum_visible (A : Finset G) :
    Fintype.card G * (∑ s, Fintype.card (Visible A s)) ≤ G12.Finite.labelledCount A := by
  have h := Fintype.card_le_of_injective (enc A) (enc_inj A)
  rw [Fintype.card_prod,Fintype.card_sigma,Fintype.card_subtype] at h
  rw [G12.GraphReduction.count,← sum_filter,sum_const, nsmul_eq_mul,mul_one]
  exact h

def colEq (K : Type) : Cols K ≃ K × K × K where
  toFun c := (c 0,c 1,c 2)
  invFun c := ![c.1,c.2.1,c.2.2]
  left_inv c := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl <;> rfl
  right_inv _ := rfl

lemma col_av {K : Type} [Fintype K] [Nonempty K] (f : Cols K → ℝ) :
    av f = av fun y => av fun v => av fun t => f ![y,v,t] := by
  rw [show av f = av (fun p : K × K × K => f ((colEq K).symm p)) from
      Fintype.expect_equiv (colEq K) _ _ (fun p =>
        (congrArg f ((colEq K).symm_apply_apply p)).symm)]
  simp only [G12.Chrom.avAB,colEq,Equiv.coe_fn_symm_mk]

lemma row_av {K : Type} [Fintype K] [Nonempty K] (f : (Fin 5 → K) → ℝ) :
    av f = av fun a => av fun b => av fun c => av fun d => av fun e => f ![a,b,c,d,e] := by
  rw [show av f = av (fun p : Green.Five K => f (five.symm p)) from
      Fintype.expect_equiv five _ _ (fun p => (congrArg f (five.symm_apply_apply p)).symm)]
  simp only [G12.Chrom.avAB,five,Equiv.coe_fn_symm_mk,Green.Five]

def wbit (A : Finset G) (s : G) (x : ↥(overlap A s)) (v : G) : ℝ :=
  if (x:G)+v ∈ A then 1 else 0

lemma indicator (A : Finset G) (s : G) (p : Rows A s × Cols G) :
    (if good A s p then (1:ℝ) else 0) =
      ∏ e ∈ kept, wbit A s (p.1 e.1) (shape s p.2 (col e)) := by
  classical
  by_cases h : good A s p
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    exact fun e he => if_pos (h e he)
  · rw [if_neg h]
    symm
    unfold good at h
    push Not at h
    obtain ⟨e,he,hfalse⟩ := h
    exact prod_eq_zero he (if_neg hfalse)

lemma shape_prod (A : Finset G) (s : G) (r : Rows A s) (c : Cols G) :
    (∏ e ∈ kept, wbit A s (r e.1) (shape s c (col e))) =
      wbit A s (r 0) (c 0) *
      (wbit A s (r 1) (c 0)*wbit A s (r 1) (c 1)) *
      (wbit A s (r 2) (c 1)*wbit A s (r 2) (c 2)) *
      (wbit A s (r 3) (c 1)*wbit A s (r 3) (c 2)) *
      (wbit A s (r 4) (c 2)*wbit A s (r 4) (c 0)) := by
  rw [show kept = {(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1),(4,0),(4,2)} from by decide +kernel]
  have Y1 : shape s c 1 = c 0 := rfl
  have Y3 : shape s c 3 = c 1 := rfl
  have Y4 : shape s c 4 = c 2 := rfl
  simp (config := { decide := true }) [col,Y1,Y3,Y4,mul_assoc]

lemma m0 {K : Type} (a b c d e : K) : (![a,b,c,d,e]:Fin 5→K) 0=a := rfl
lemma m1 {K : Type} (a b c d e : K) : (![a,b,c,d,e]:Fin 5→K) 1=b := rfl
lemma m2 {K : Type} (a b c d e : K) : (![a,b,c,d,e]:Fin 5→K) 2=c := rfl
lemma m3 {K : Type} (a b c d e : K) : (![a,b,c,d,e]:Fin 5→K) 3=d := rfl
lemma m4 {K : Type} (a b c d e : K) : (![a,b,c,d,e]:Fin 5→K) 4=e := rfl
lemma f0 {K : Type} (a b c : K) : (![a,b,c]:Cols K) 0=a := rfl
lemma f1 {K : Type} (a b c : K) : (![a,b,c]:Cols K) 1=b := rfl
lemma f2 {K : Type} (a b c : K) : (![a,b,c]:Cols K) 2=c := rfl

lemma pushcnt (k : ℝ) (f : G → G → ℝ) :
    k * (av fun x => av fun y => f x y) = av fun x => av fun y => k*f x y := by
  simp only [left]
lemma core_eq (A : Finset G) (s : G) [Nonempty ↥(overlap A s)] :
    (av fun p => if good A s p then (1:ℝ) else 0) = NProb (wbit A s) := by
  classical
  rw [G12.Chrom.avAB,G12.Slice.comm]
  simp only [indicator,shape_prod,col_av,row_av,m0,m1,m2,m3,m4,f0,f1,f2]
  unfold NProb NMass NPair
  simp only [pushcnt]
  apply cong; intro y
  apply cong; intro v
  apply cong; intro t
  simp only [left,right]
  rw [show (av fun x => wbit A s x t * wbit A s x y) =
      av (fun x => wbit A s x y * wbit A s x t) by exact cong fun x => mul_comm ..]
  ring

def rowNum (A : Finset G) (s : G) : ℝ := (overlap A s).card
def colNum (A : Finset G) (s v : G) : ℝ :=
  Nat.card {x : ↥(overlap A s) // (x:G)+v ∈ A}
def cubeMoment (A : Finset G) (s : G) : ℝ := ∑ v, (colNum A s v)^3

theorem local_bound (A : Finset G) (s : G) :
    (cubeMoment A s)^3/(rowNum A s)^4 ≤ (Fintype.card (Visible A s) : ℝ) := by
  classical
  by_cases h0 : rowNum A s=0
  · rw [h0,zero_pow (by decide : 4≠0),div_zero]; positivity
  have hp : 0 < rowNum A s := lt_of_le_of_ne (by unfold rowNum; positivity) (Ne.symm h0)
  have qcard : 0 < (overlap A s).card := by unfold rowNum at hp; exact_mod_cast hp
  letI : Nonempty ↥(overlap A s) := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp qcard
    exact ⟨⟨x,hx⟩⟩
  have Np : 0 < (Fintype.card G:ℝ) := by positivity
  have w0 (x : ↥(overlap A s)) (y : G) : 0 ≤ wbit A s x y := by unfold wbit; split <;> positivity
  have h := nine_moment (wbit A s) w0
  rw [← core_eq, G12.SubGroupFibers.indicatorMass (good A s)] at h
  have eq1 (v : G) : NMass (wbit A s) v = colNum A s v / rowNum A s := by
    unfold NMass wbit colNum rowNum
    rw [G12.SubGroupFibers.indicatorMass]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  have H : (av fun y => (NMass (wbit A s) y)^3) =
      cubeMoment A s / ((Fintype.card G:ℝ)*(rowNum A s)^3) := by
    simp only [eq1, av,Fintype.expect_eq_sum_div_card,div_pow,Finset.sum_div,cubeMoment]
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,mul_inv_rev,mul_assoc]
  rw [H, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,Fintype.card_coe] at h
  push_cast at h
  have d1 : 0 < ((Fintype.card G:ℝ)*rowNum A s^3)^3 := by positivity
  have d2 : 0 < (rowNum A s)^5 * (Fintype.card G:ℝ)^3 := by positivity
  change (cubeMoment A s / ((Fintype.card G:ℝ) * (rowNum A s)^3))^3 ≤
      (Fintype.card (Visible A s):ℝ) / ((rowNum A s)^5*(Fintype.card G:ℝ)^3) at h
  rw [div_pow,div_le_div_iff₀ d1 d2] at h
  apply (div_le_iff₀ (pow_pos hp _)).2
  refine le_of_mul_le_mul_right ?_ d2
  convert h using 1 <;> unfold rowNum <;> ring

theorem root_moment_count (A : Finset G) :
    (Fintype.card G : ℝ) * (∑ s, (cubeMoment A s)^3/(rowNum A s)^4) ≤
      G12.cyclicCount A := by
  rw [G12.cyclic_eq]
  have c : (Fintype.card G:ℝ) * (∑ s,(Fintype.card (Visible A s):ℝ)) ≤
      G12.Finite.labelledCount A := by exact_mod_cast sum_visible A
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => local_bound A s) (by positivity)).trans c

#print axioms root_moment_count
end G12.RootMoment

