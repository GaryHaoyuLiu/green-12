import G12.GraphLabels

/- Uniformly sampled graph with values in a prescribed alphabet. -/
namespace G12.GraphReduction
open Finset G12.Finite
open scoped Classical
noncomputable section

variable {H U G : Type}

def put (s : E → H) (a : E → U) (f : H → U) (h : H) : U :=
  if hs : ∃ e, s e = h then a hs.choose else f h

lemma put_apply (s : E → H) (hs : Function.Injective s) (a : E → U) (f : H → U) (e : E) :
    put s a f (s e) = a e := by
  have he : ∃ j, s j=s e := ⟨e,rfl⟩
  rw [put,dif_pos he,hs he.choose_spec]

lemma overwrite (s : E → H) (a b : E → U) (f : H → U) : put s a (put s b f) = put s a f := by
  funext h
  unfold put
  split <;> rfl

lemma put_self (s : E → H) (f : H → U) : put s (f ∘ s) f = f := by
  funext h
  unfold put
  split
  · next e => exact congrArg f e.choose_spec
  · rfl

def redistribute (s : E → H) (hs : Function.Injective s) (a : E → U) :
    (E → U) × {f : H → U // f ∘ s = a} ≃ (H → U) where
  toFun p := put s p.1 p.2.val
  invFun g := (g ∘ s,⟨put s a g,funext (fun e => put_apply s hs a g e)⟩)
  left_inv p := by
    apply Prod.ext
    · exact funext (fun e => put_apply s hs _ _ e)
    · apply Subtype.ext
      change put s a (put s p.1 p.2.val) = p.2.val
      rw [overwrite]
      exact (congrArg (fun b => put s b p.2.val) p.2.property.symm).trans (put_self _ _)
  right_inv g := (overwrite _ _ _ _).trans (put_self _ _)

variable [Fintype H] [Fintype U]

theorem independent [DecidableEq U] (s : E → H) (hs : Function.Injective s) (a : E → U) :
    Fintype.card U ^15 * (∑ f : H → U, if f ∘ s = a then 1 else 0 : ℕ) =
    Fintype.card U ^ Fintype.card H := by
  have h := Fintype.card_congr (redistribute s hs a)
  rw [Fintype.card_prod,Fintype.card_fun, Fintype.card_fun] at h
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
  exact h

variable [AddCommGroup H] [AddCommGroup G] [Fintype G]

def graph (g : H → G) : Finset (H × G) :=
  univ.image (fun h => (h,g h))

omit [AddCommGroup G] [AddCommGroup H] [Fintype G] in
lemma graph_card (g : H → G) : (graph g).card = Fintype.card H := by
  rw [graph, card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), card_univ]

omit [Fintype G] in
lemma graph_iff (g : H → G) (s : Grid H) (a : Grid G) :
    valid (graph g) (join (s,a)) ↔ lab a = g ∘ lab s := by
  have eq (e : E) : lab (join (s,a)) e = (lab s e,lab a e) := rfl
  simp only [valid,eq,graph,mem_image,mem_univ,true_and,Prod.mk.injEq,exists_eq_left]
  exact ⟨fun h => funext fun e => (h e).symm,fun h e => (congrFun h e).symm⟩

def lifted (g : H → G) (s : Grid H) : ℕ :=
  ∑ a : Grid G, if lab a = g ∘ lab s then 1 else 0

lemma lifted_total (g : H → G) :
    labelledCount (graph g) = ∑ s, lifted g s := by
  rw [count, ← Equiv.sum_comp (join (H:=H) (G:=G)),Fintype.sum_prod_type]
  simp only [graph_iff,lifted]
#print axioms independent
#print axioms lifted_total

omit [Fintype G] in
lemma point_sample (A : Finset G) (s : Grid H) (hs : Function.Injective (lab s)) (a : Grid G) :
    A.card ^15 * (∑ f : H → ↥A, if lab a = (Subtype.val ∘ f) ∘ lab s then 1 else 0 : ℕ) =
    A.card ^ Fintype.card H * (if valid A a then 1 else 0) := by
  by_cases ha : valid A a
  · let b : E → ↥A := fun e => ⟨lab a e, ha e⟩
    have he (f : H → ↥A) : lab a = (Subtype.val ∘ f) ∘ lab s ↔ f ∘ lab s = b := by
      constructor
      · intro h; exact funext fun e => Subtype.ext (congrFun h e).symm
      · intro h; exact funext fun e => congrArg Subtype.val (congrFun h e).symm
    simp only [he,ha,if_true,mul_one]
    simpa only [Fintype.card_coe] using independent (lab s) hs b
  · have he (f : H → ↥A) : lab a ≠ (Subtype.val ∘ f) ∘ lab s := by
      intro h; apply ha; intro e; rw [h]; exact (f _).property
    simp [he,ha]

lemma sample_exact (A : Finset G) (s : Grid H) (hs : Function.Injective (lab s)) :
    A.card ^15 * (∑ f : H → ↥A, lifted (Subtype.val ∘ f) s) =
    A.card ^ Fintype.card H * labelledCount A := by
  unfold lifted
  rw [sum_comm,count,mul_sum,mul_sum]
  exact sum_congr rfl fun a _ => point_sample A s hs a

lemma sample_upper (A : Finset G) (s : Grid H) :
    A.card ^15 * (∑ f : H → ↥A, lifted (Subtype.val ∘ f) s) ≤
    A.card ^ Fintype.card H * labelledCount A +
      (if Function.Injective (lab s) then 0 else 1) *
        (A.card ^15 * A.card ^ Fintype.card H * Fintype.card G) := by
  by_cases hs : Function.Injective (lab s)
  · rw [sample_exact A s hs,if_pos hs,zero_mul,add_zero]
  rw [if_neg hs,one_mul]
  apply le_add_left
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _f : H → ↥A, Fintype.card G := sum_le_sum fun f _ => connected _
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_id]

#print axioms sample_upper

theorem gross (A : Finset G) :
    Fintype.card H * (A.card ^15 * ∑ f : H → ↥A, labelledCount (graph (Subtype.val ∘ f))) ≤
      Fintype.card H ^ 10 * A.card ^ Fintype.card H *
      (Fintype.card H * labelledCount A + 105 * Fintype.card G * A.card ^15) := by
  have h := sum_le_sum (s:=univ) fun (s : Grid H) _ => sample_upper A s
  rw [← mul_sum,sum_add_distrib,sum_const,← sum_mul,nsmul_eq_mul,Nat.cast_id,card_univ,
    grid_size,sum_comm] at h
  simp only [← lifted_total] at h
  have h' := Nat.mul_le_mul_right (A.card ^15 * A.card ^ Fintype.card H * Fintype.card G)
      (collisions H)
  have h'' := Nat.mul_le_mul_left (Fintype.card H) h
  linarith only [h', h'']

#print axioms gross
end
end G12.GraphReduction

