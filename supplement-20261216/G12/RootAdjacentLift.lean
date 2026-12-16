import G12.RootAdjacentNine
import G12.RootMomentLift
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
noncomputable section
namespace G12.RootAdjacent
open G12.GraphReduction G12.Slice G12.RootBlock G12.RootMoment Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

abbrev AdjRows (A : Finset G) (s : G) := (Fin 4 → ↥(overlap A s)) × G
def adjr {A : Finset G} {s : G} (r : AdjRows A s) : Fin 5 → G :=
  ![(r.1 0 : G),(r.1 1 : G),r.2,(r.1 2 : G),(r.1 3 : G)]
def adjc (s : G) (c : Cols G) : Fin 5 → G := ![0,s,c 0,c 1,c 2]
def adjKept : Finset E := univ.filter fun e => col e ≠ 0 ∧ col e ≠ 1
def adjGood (A : Finset G) (s : G) (q : AdjRows A s × Cols G) : Prop :=
  ∀ e ∈ adjKept, adjr q.1 e.1 + adjc s q.2 (col e) ∈ A
abbrev AdjVisible (A : Finset G) (s : G) := {q : AdjRows A s × Cols G // adjGood A s q}

def adjgrid (A : Finset G) (g s : G) (p : AdjVisible A s) : Grid G :=
  (fun i => adjr p.val.1 i - g, fun i => adjc s p.val.2 i + g)

lemma adjlab (A : Finset G) (g s : G) (p : AdjVisible A s) (e : E) :
    lab (adjgrid A g s p) e = adjr p.val.1 e.1 + adjc s p.val.2 (col e) := by
  unfold lab adjgrid
  simp only
  abel

lemma adjr_mem {A : Finset G} {s : G} (r : AdjRows A s) (i : Fin 5) (hi : i≠2) :
    adjr r i ∈ overlap A s := by
  have dis : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide +kernel
  rcases dis with rfl|rfl|rfl|rfl|rfl
  · exact (r.1 0).property
  · exact (r.1 1).property
  · contradiction
  · exact (r.1 2).property
  · exact (r.1 3).property

lemma adjvalid (A : Finset G) (g s : G) (p : AdjVisible A s) : valid A (adjgrid A g s p) := by
  intro e
  rw [adjlab]
  have e2 (j : Fin 3) : col ((2:Fin 5),j) ≠ 0 ∧ col ((2:Fin 5),j) ≠ 1 := by
    revert j; decide +kernel
  have pr (h : col e=0 ∨ col e=1) : adjr p.val.1 e.1 ∈ overlap A s := by
    apply adjr_mem; intro E
    rcases e with ⟨i,j⟩
    change i=2 at E; subst i
    rcases h with h|h
    · exact (e2 j).1 h
    · exact (e2 j).2 h
  by_cases h0 : col e=0
  · simpa [h0,adjc] using (mem_filter.mp (pr (Or.inl h0))).1
  by_cases h1 : col e=1
  · rw [h1,show adjc s p.val.2 1 = s from rfl]
    exact (mem_filter.mp (pr (Or.inr h1))).2
  exact p.property e (mem_filter.mpr ⟨mem_univ _,h0,h1⟩)

def adjenc (A : Finset G) (p : G × (Σ s : G, AdjVisible A s)) :
    {q : Grid G // valid A q} := ⟨adjgrid A p.1 p.2.1 p.2.2,adjvalid A p.1 p.2.1 p.2.2⟩

lemma adj_inj (A : Finset G) : Function.Injective (adjenc A) := by
  rintro ⟨g,s,P⟩ ⟨h,t,Q⟩ he
  have eq := congrArg Subtype.val he
  change adjgrid A g s P = adjgrid A h t Q at eq
  have e1 : g=h := by
    simpa [adjgrid,adjc] using congrArg (fun x : Grid G => x.2 0) eq
  subst h
  have e2 : s=t := add_right_cancel (congrArg (fun x : Grid G => x.2 1) eq)
  subst t
  have rr (i : Fin 5) : adjr P.val.1 i = adjr Q.val.1 i :=
    sub_left_inj.mp (congrArg (fun x : Grid G => x.1 i) eq)
  have eqx : P.val.1 = Q.val.1 := by
    apply Prod.ext
    · funext i; apply Subtype.ext
      have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i; decide +kernel
      rcases e with rfl|rfl|rfl|rfl
      · exact rr 0
      · exact rr 1
      · exact rr 3
      · exact rr 4
    · exact rr 2
  have eqy : P.val.2=Q.val.2 := by
    funext i
    have e : i=0 ∨ i=1 ∨ i=2 := by revert i; decide +kernel
    rcases e with rfl|rfl|rfl
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 2) eq)
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 3) eq)
    · exact add_right_cancel (congrArg (fun q : Grid G => q.2 4) eq)
  have eP : P=Q := Subtype.ext (Prod.ext eqx eqy)
  subst Q
  rfl

lemma sum_adj (A : Finset G) :
    Fintype.card G * (∑ s, Fintype.card (AdjVisible A s)) ≤ G12.Finite.labelledCount A := by
  have h := Fintype.card_le_of_injective (adjenc A) (adj_inj A)
  rw [Fintype.card_prod,Fintype.card_sigma,Fintype.card_subtype] at h
  rw [G12.GraphReduction.count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h

def Wbit (A : Finset G) (x y : G) : ℝ := if x+y∈A then 1 else 0

lemma Wpos (A : Finset G) (x y : G) : 0 ≤ Wbit A x y := by unfold Wbit; split <;> positivity
lemma Wmean (A : Finset G) (x : G) : (av fun y => Wbit A x y) = (A.card:ℝ)/Fintype.card G := by
  have e := Fintype.expect_equiv (Equiv.addLeft x) (fun y => Wbit A x y)
    (fun y => if y∈A then (1:ℝ) else 0) (fun _ => rfl)
  unfold av
  rw [e,Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp

lemma adjprod (A : Finset G) (s : G) (q : AdjRows A s × Cols G) :
    (if adjGood A s q then (1:ℝ) else 0) =
      Wbit A (q.1.1 0:G) (q.2 0) *
      (Wbit A (q.1.1 1:G) (q.2 0) * Wbit A (q.1.1 1:G) (q.2 1)) *
      (Wbit A q.1.2 (q.2 0) * Wbit A q.1.2 (q.2 1) * Wbit A q.1.2 (q.2 2)) *
      (Wbit A (q.1.1 2:G) (q.2 1) * Wbit A (q.1.1 2:G) (q.2 2)) *
      Wbit A (q.1.1 3:G) (q.2 2) := by
  classical
  have eq : (if adjGood A s q then (1:ℝ) else 0) =
      ∏ e ∈ adjKept, Wbit A (adjr q.1 e.1) (adjc s q.2 (col e)) := by
    by_cases h : adjGood A s q
    · rw [if_pos h]; symm; exact prod_eq_one fun e he => if_pos (h e he)
    · rw [if_neg h]; symm
      unfold adjGood at h
      push Not at h
      obtain ⟨e,he,hf⟩ := h
      exact prod_eq_zero he (if_neg hf)
  rw [eq,show adjKept = {(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)}
      from by decide +kernel]
  have Y2 : adjc s q.2 2 = q.2 0 := rfl
  have Y3 : adjc s q.2 3 = q.2 1 := rfl
  have Y4 : adjc s q.2 4 = q.2 2 := rfl
  have X0 : adjr q.1 0 = (q.1.1 0 : G) := rfl
  have X1 : adjr q.1 1 = (q.1.1 1 : G) := rfl
  have X2 : adjr q.1 2 = q.1.2 := rfl
  have X3 : adjr q.1 3 = (q.1.1 2 : G) := rfl
  have X4 : adjr q.1 4 = (q.1.1 3 : G) := rfl
  simp (config := { decide := true }) [Y2,Y3,Y4,X0,X1,X2,X3,X4,col,mul_assoc]

lemma avg4 {K : Type} [Fintype K] [Nonempty K] (f : (Fin 4 → K) → ℝ) :
    av f = av fun a => av fun b => av fun c => av fun d => f ![a,b,c,d] := by
  let eq4 : (Fin 4 → K) ≃ K×K×K×K :=
    { toFun := fun x => (x 0,x 1,x 2,x 3), invFun := fun p => ![p.1,p.2.1,p.2.2.1,p.2.2.2],
      left_inv := fun x => by funext i; have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i; decide +kernel
                              rcases e with rfl|rfl|rfl|rfl <;> rfl,
      right_inv := fun _ => rfl }
  rw [show av f = av (fun p : K×K×K×K => f (eq4.symm p)) from
      Fintype.expect_equiv eq4 _ _ (fun p => (congrArg f (eq4.symm_apply_apply p)).symm)]
  simp only [eq4,G12.Chrom.avAB,Equiv.coe_fn_symm_mk]

lemma gg0 {K : Type} (a b c d : K) : (![a,b,c,d]:Fin 4→K) 0=a := rfl
lemma gg1 {K : Type} (a b c d : K) : (![a,b,c,d]:Fin 4→K) 1=b := rfl
lemma gg2 {K : Type} (a b c d : K) : (![a,b,c,d]:Fin 4→K) 2=c := rfl
lemma gg3 {K : Type} (a b c d : K) : (![a,b,c,d]:Fin 4→K) 3=d := rfl

lemma adj_core_eq (A : Finset G) (s : G) [Nonempty ↥(overlap A s)] :
    (av fun p => if adjGood A s p then (1:ℝ) else 0) = AProb (wbit A s) (Wbit A) := by
  classical
  rw [G12.Chrom.avAB,G12.Slice.comm]
  simp only [adjprod,col_av, f0,f1,f2]
  unfold AProb ATriple NMass NPair
  apply cong; intro y
  apply cong; intro v
  apply cong; intro t
  rw [G12.Chrom.avAB,avg4]
  simp only [gg0,gg1,gg2,gg3,left,right]
  have hw (x : ↥(overlap A s)) (v : G) : Wbit A x.val v = wbit A s x v := rfl
  simp only [hw]
  rw [show (av fun x => wbit A s x v*wbit A s x t) =
      av (fun x => wbit A s x t*wbit A s x v) from cong fun x => mul_comm ..]
  ring

def colPair (A : Finset G) (s y v : G) : ℝ :=
  Nat.card {a : ↥(overlap A s) // (a:G)+y ∈ A ∧ (a:G)+v ∈ A}

def adjWord (A : Finset G) (s x : G) : ℝ :=
  if rowNum A s=0 then 0 else
  ∑ y, ∑ v, colNum A s y * colPair A s y v * Wbit A x y * Wbit A x v

lemma adjBound (A : Finset G) (s : G) :
    (∑ x, adjWord A s x ^ 2) ≤ (A.card:ℝ) * Fintype.card (AdjVisible A s) := by
  classical
  by_cases h0 : rowNum A s=0
  · simp [adjWord,h0]; positivity
  have hp : 0 < rowNum A s := lt_of_le_of_ne (by unfold rowNum; positivity) (Ne.symm h0)
  have qcard : 0 < (overlap A s).card := by unfold rowNum at hp; exact_mod_cast hp
  letI : Nonempty ↥(overlap A s) := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp qcard
    exact ⟨⟨x,hx⟩⟩
  have h := adjacent_pointwise_cs (wbit A s) (Wbit A) _ (Wpos A) (Wmean A)
  rw [← adj_core_eq, G12.SubGroupFibers.indicatorMass (adjGood A s)] at h
  have mEq (y : G) : NMass (wbit A s) y = colNum A s y / rowNum A s := by
    unfold NMass wbit colNum rowNum
    rw [G12.SubGroupFibers.indicatorMass]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  have pEq (y v : G) : NPair (wbit A s) y v = colPair A s y v / rowNum A s := by
    unfold NPair wbit colPair rowNum
    have e (x : ↥(overlap A s)) :
        ((if x.val+y∈A then (1:ℝ) else 0) * if x.val+v∈A then 1 else 0) =
        if x.val+y∈A ∧ x.val+v∈A then 1 else 0 := by
      by_cases hy : x.val+y∈A <;> by_cases hv : x.val+v∈A <;> simp [hy,hv]
    simp only [e]
    rw [G12.SubGroupFibers.indicatorMass]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  let n := (Fintype.card G:ℝ)
  let b := rowNum A s
  have eA (x : G) : AInner (wbit A s) (Wbit A) x = adjWord A s x / (n^2*b^2) := by
    unfold AInner
    simp only [mEq,pEq,adjWord,h0,if_false,av,Fintype.expect_eq_sum_div_card]
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro v _
    unfold n b
    ring
  simp only [eA,av,Fintype.expect_eq_sum_div_card,div_pow,Finset.sum_div,
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  push_cast at h
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : 0 < n^5*b^4 := mul_pos (pow_pos hn _) (pow_pos hp _)
  have hm : (∑ x, adjWord A s x^2)/(n^5*b^4) ≤
      ((A.card:ℝ)*Fintype.card (AdjVisible A s))/(n^5*b^4) := by
    simp only [← Finset.sum_div] at h
    convert h using 1 <;> unfold n b rowNum <;> field_simp <;> ring
  exact (div_le_div_iff_of_pos_right hd).mp hm

theorem adjacent_strong_count (A : Finset G) :
    (Fintype.card G : ℝ)/(A.card:ℝ) * (∑ s, ∑ x, adjWord A s x ^ 2) ≤ G12.cyclicCount A := by
  by_cases ea : A.card=0
  · simp [ea]
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ea
  have c : (Fintype.card G:ℝ) * (∑ s,(Fintype.card (AdjVisible A s):ℝ)) ≤
      G12.cyclicCount A := by rw [G12.cyclic_eq]; exact_mod_cast sum_adj A
  have e := sum_le_sum (s:=univ) fun s _ => adjBound A s
  rw [← mul_sum] at e
  calc
    _ ≤ (Fintype.card G:ℝ)/(A.card:ℝ) * ((A.card:ℝ) * ∑ s,(Fintype.card (AdjVisible A s):ℝ)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = (Fintype.card G:ℝ) * (∑ s, (Fintype.card (AdjVisible A s):ℝ)) := by field_simp
    _ ≤ _ := c

#print axioms adjacent_strong_count
end G12.RootAdjacent

