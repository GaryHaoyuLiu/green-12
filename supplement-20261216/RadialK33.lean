import RadialGeom
namespace G12.Radial
open Finset Module
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Fintype K] [NeZero (2:K)]
abbrev T (K : Type) := Fin 3 → V K
def Col (x : T K) : Prop := x 1 = x 0 ∨ ∃ t : K, x 2 - x 0 = t • (x 1 - x 0)
def Diag (x : T K) : Prop := x 1 = x 0 ∧ x 2 = x 0
def star (x : T K) (r : Fin 3 → K) := univ.filter fun y : V K => ∀ i, Q (x i + y) = r i

lemma orth_calc (u v a b : V K)
    (hu : Q (u+a) = Q (u+b)) (hv : Q (v+a) = Q (v+b)) :
    (u - v) ⬝ᵥ (a - b) = 0 := by
  apply (mul_eq_zero.mp (show 2*((u-v) ⬝ᵥ (a-b)) = 0 from ?_)).resolve_left (NeZero.ne (2:K))
  simp only [Q,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    dotProduct_comm a u,dotProduct_comm a v,dotProduct_comm b u,dotProduct_comm b v] at hu hv ⊢
  linear_combination hu - hv

lemma either_col (x y : T K) (r : Fin 3 → K) (h : ∀ j, y j ∈ star x r) :
    Col x ∨ Col y := by
  by_cases hx : x 1 = x 0
  · exact .inl (.inl hx)
  by_cases hy : y 1 = y 0
  · exact .inr (.inl hy)
  have eq (i j : Fin 3) : Q (x i+y j) = Q (x i+y 0) :=
    ((mem_filter.mp (h j)).2 i).trans ((mem_filter.mp (h 0)).2 i).symm
  have p (i j : Fin 3) := orth_calc _ _ _ _ (eq i j) (eq 0 j)
  exact (orth _ (x 2-x 0) _ (y 2-y 0) (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    (p 1 1) (p 1 2) (p 2 1) (p 2 2)).imp Or.inr Or.inr

lemma star_card (x : T K) (r : Fin 3 → K) : #(star x r) ≤ 2*q K^2 := by
  apply le_trans _ (sphere (x 0) (r 0))
  exact card_le_card (fun _ hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2 0⟩)

lemma star_pair (x : T K) (r : Fin 3 → K) (h : ¬Diag x) : #(star x r) ≤ 2*q K := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ x 0 := by
    by_contra! h'
    exact h ⟨h' 1,h' 2⟩
  apply le_trans _ (pair _ _ hi (r i) (r 0))
  exact card_le_card (fun _ hy => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hy).2 i,(mem_filter.mp hy).2 0⟩)

lemma compat (x : T K) (r : Fin 3 → K) (hs : (star x r).Nonempty)
    (t : K) (ht : x 2 - x 0 = t • (x 1 - x 0)) :
    r 2 = (1-t)*r 0+t*r 1+t*(t-1)*Q (x 1-x 0) := by
  obtain ⟨v,hv⟩ := hs
  have e := (mem_filter.mp hv).2
  rw [← e 2,← e 0,← e 1,sub_eq_iff_eq_add.mp ht]
  simp only [Q,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def ds (r : Fin 3 → K) (t : K) :=
  univ.filter fun d : V K => r 2 = (1-t)*r 0+t*r 1+t*(t-1)*Q d
lemma ds_sum (r : Fin 3 → K) : ∑ t : K, #(ds r t) ≤ 4*q K^3 := by
  have aux (t : K) :
      #(ds r t) ≤ (if t=0 then q K^3 else 0) + (if t=1 then q K^3 else 0) + 2*q K^2 := by
    have he : #(ds r t) ≤ q K^3 := (card_le_univ _).trans (sizeV K).le
    by_cases hz : t=0
    · rw [if_pos hz]; omega
    by_cases hu : t=1
    · rw [if_pos hu]; omega
    rw [if_neg hz,if_neg hu,add_zero,zero_add]
    apply le_trans _ (sphere 0 ((r 2-(1-t)*r 0-t*r 1)/(t*(t-1))))
    apply card_le_card
    intro d hd
    have e := (mem_filter.mp hd).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [zero_add]
    apply (eq_div_iff (mul_ne_zero hz (sub_ne_zero.mpr hu))).mpr
    linear_combination -e
  apply le_trans (sum_le_sum (s:=univ) fun t _ => aux t)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  unfold q
  exact le_of_eq (by ring)

lemma col_count (r : Fin 3 → K) :
    #{x : T K | Col x ∧ (star x r).Nonempty} ≤ 5*q K^6 := by
  let C := (univ : Finset (V K × V K)).image fun p => (![p.1,p.1,p.2] : T K)
  let D (t : K) := ((univ : Finset (V K)) ×ˢ (ds r t)).image
    fun p => (![p.1,p.2+p.1,t • p.2+p.1] : T K)
  have hc : #C ≤ q K^6 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,sizeV,←pow_add]
  have hd (t : K) : #(D t) ≤ q K ^3 * #(ds r t) := by
    refine card_image_le.trans ?_
    rw [card_product,card_univ,sizeV]
  have sub : (univ.filter fun x : T K => Col x ∧ (star x r).Nonempty) ⊆ C ∪ univ.biUnion D := by
    intro x hx
    obtain ⟨h,hs⟩ := (mem_filter.mp hx).2
    rcases h with h|⟨t,ht⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨(x 0,x 2),mem_univ _,?_⟩
      funext i
      fin_cases i <;> simp [h]
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨t,mem_univ _,mem_image.mpr ⟨(x 0,x 1 - x 0),mem_product.mpr
        ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,compat x r hs t ht⟩⟩,?_⟩⟩
      funext i
      fin_cases i <;> simp [←ht]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have hd' := card_biUnion_le.trans (sum_le_sum (s:=univ) fun t _ => hd t)
  rw [← mul_sum] at hd'
  exact (Nat.add_le_add hc (hd'.trans (Nat.mul_le_mul_left _ (ds_sum r)))).trans
    (le_of_eq (by ring))

lemma diag_card (K : Type) [Field K] [Fintype K] :
    #{x : T K | Diag x} ≤ q K ^3 := by
  have h : (univ.filter fun x : T K => Diag x) ⊆
      (univ : Finset (V K)).image fun u => (fun _ : Fin 3 => u) := by
    intro x hx
    obtain ⟨h1,h2⟩ := (mem_filter.mp hx).2
    refine mem_image.mpr ⟨x 0,mem_univ _,?_⟩
    funext i
    fin_cases i <;> simp [h1,h2]
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ,sizeV]))

def match3 (R : Fin 3 → Fin 3 → K) (x y : T K) : Prop :=
  ∀ j, y j ∈ star x (R j)

lemma match_count (R : Fin 3 → Fin 3 → K) (x : T K) :
    (∑ y : T K, if match3 R x y then 1 else 0 : ℕ) = ∏ j, #(star x (R j)) := by
  have eq : (univ.filter fun y : T K => match3 R x y) =
      Fintype.piFinset (fun j => star x (R j)) := by
    ext
    simp [Fintype.mem_piFinset,match3]
  rw [←card_filter,eq,Fintype.card_piFinset]

lemma sum_col (R : Fin 3 → Fin 3 → K) :
    (∑ x : T K, ∑ y : T K, if Col x ∧ match3 R x y then 1 else 0 : ℕ) ≤ 48 * q K^9 := by
  have aux (x : T K) :
      (∑ y : T K, if Col x ∧ match3 R x y then 1 else 0 : ℕ) ≤
        (if Diag x then (2*q K^2)^3 else 0) +
        (if Col x ∧ (star x (R 0)).Nonempty then (2*q K)^3 else 0) := by
    by_cases hc : Col x
    · simp only [hc,true_and,match_count]
      by_cases hd : Diag x
      · rw [if_pos hd]
        apply le_add_right
        have h := prod_le_prod (s:=univ) (fun j _ => Nat.zero_le _)
          (fun j _ => star_card x (R j))
        simpa using h
      rw [if_neg hd,zero_add]
      by_cases hs : (star x (R 0)).Nonempty
      · rw [if_pos hs]
        have h := prod_le_prod (s:=univ) (fun j _ => Nat.zero_le _)
          (fun j _ => star_pair x (R j) hd)
        simpa using h
      rw [if_neg hs, prod_eq_zero (mem_univ 0) (by simp [not_nonempty_iff_eq_empty.mp hs])]
    · simp [hc]
  apply le_trans (sum_le_sum (s:=univ) fun x _ => aux x)
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,Nat.cast_id]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (diag_card K))
    (Nat.mul_le_mul_right _ (col_count (R 0))))
  exact le_of_eq (by ring)

theorem third (r : Fin 3 → K) : ∑ x : T K, #(star x r)^3 ≤ 96*q K^9 := by
  let R := fun _ : Fin 3 => r
  let S := fun i : Fin 3 => fun _ : Fin 3 => r i
  have aux (x y : T K) :
      (if match3 R x y then 1 else 0 : ℕ) ≤
      (if Col x ∧ match3 R x y then 1 else 0) + (if Col y ∧ match3 S y x then 1 else 0) := by
    by_cases h : match3 R x y
    · have hs : match3 S y x := by
        intro i
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        intro j
        rw [add_comm]
        exact (mem_filter.mp (h j)).2 i
      rcases either_col x y r h with hx|hy
      · simp [hx,h]
      · simp [hy,hs,h]
    · simp [h]
  have e := sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun y _ => aux x y
  simp only [match_count,sum_add_distrib,R,prod_const,card_univ,Fintype.card_fin] at e
  apply e.trans
  rw [sum_comm (f:=fun x y => if Col y ∧ match3 S y x then (1:ℕ) else 0)]
  exact (Nat.add_le_add (sum_col R) (sum_col S)).trans (le_of_eq (by ring))

#print axioms third

end
end G12.Radial
