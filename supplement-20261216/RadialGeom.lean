import G12.CriticalIff
namespace G12.Radial
open Finset Module
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
abbrev V (K : Type) := Fin 3 → K
def Q (u : V K) := u ⬝ᵥ u
def lin (d : V K) : V K →ₗ[K] K where
  toFun u := d ⬝ᵥ u
  map_add' := dotProduct_add d
  map_smul' := by intro c u; simp [dotProduct_smul]

lemma find_unit {d : V K} (hd : d ≠ 0) : ∃ w, d ⬝ᵥ w = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  exact ⟨Pi.single i (d i)⁻¹,by rw [dotProduct_single, mul_inv_cancel₀ hi]⟩

lemma orth (d e a b : V K)
    (hd : d ≠ 0) (ha : a ≠ 0)
    (hda : d ⬝ᵥ a = 0) (hdb : d ⬝ᵥ b = 0)
    (hea : e ⬝ᵥ a = 0) (heb : e ⬝ᵥ b = 0) :
    (∃ t : K, e = t • d) ∨ (∃ t : K, b = t • a) := by
  by_cases h : ∃ t : K, b = t • a
  · exact .inr h
  obtain ⟨w,hw⟩ := find_unit hd
  have ind : LinearIndependent K ![b,a] := linearIndependent_fin2.mpr
    ⟨ha,fun t ht => h ⟨t,ht.symm⟩⟩
  let S := Submodule.span K (Set.range ![b,a])
  have sub (u : V K) (hu : u ⬝ᵥ a = 0) (hv : u ⬝ᵥ b = 0) :
      S ≤ LinearMap.ker (lin u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hv
    · exact hu
  have rankS : finrank K S = 2 := finrank_span_eq_card ind
  have hk : LinearMap.ker (lin d) ≠ ⊤ := by
    intro htop
    have hz : d ⬝ᵥ w = 0 := LinearMap.mem_ker.mp
      (show w ∈ LinearMap.ker (lin d) from htop.symm ▸ Submodule.mem_top)
    exact one_ne_zero (hw.symm.trans hz)
  have r := Submodule.finrank_lt hk
  rw [finrank_fin_fun] at r
  have eq := Submodule.eq_of_le_of_finrank_le (sub d hda hdb) (by omega)
  have hdle : LinearMap.ker (lin d) ≤ LinearMap.ker (lin e) := eq ▸ (sub e hea heb)
  left
  refine ⟨e ⬝ᵥ w, ?_⟩
  ext i
  let z : V K := Pi.single i 1 - d i • w
  have hz : z ∈ LinearMap.ker (lin d) := by
    change d ⬝ᵥ z = 0
    simp [z,dotProduct_sub,dotProduct_single,dotProduct_smul,hw]
  have hez : e ⬝ᵥ z = 0 := hdle hz
  simpa [z,dotProduct_sub,dotProduct_single,dotProduct_smul,sub_eq_zero, mul_comm] using hez

lemma find_dir [NeZero (2 : K)] (d : V K) (hd : d ≠ 0) :
    ∃ h : V K, d ⬝ᵥ h = 0 ∧ Q h ≠ 0 := by
  by_contra! hn
  have f := hn ![d 1,-d 0,0] (by simp [dotProduct, Fin.sum_univ_succ]; ring)
  have g := hn ![d 2,0,-d 0] (by simp [dotProduct, Fin.sum_univ_succ]; ring)
  have j := hn ![0,d 2,-d 1] (by simp [dotProduct, Fin.sum_univ_succ]; ring)
  simp [Q,dotProduct,Fin.sum_univ_succ] at f g j
  apply hd
  ext i
  have aux (x : K) (hx : 2 * (x * x) = 0) : x = 0 :=
    (mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (NeZero.ne 2)))
  fin_cases i <;> apply aux
  · change 2 * (d 0 * d 0) = 0
    linear_combination f + g - j
  · change 2 * (d 1 * d 1) = 0
    linear_combination f - g + j
  · change 2 * (d 2 * d 2) = 0
    linear_combination -f + g + j

variable [Fintype K]
abbrev q (K : Type) [Fintype K] := Fintype.card K
lemma sizeV (K : Type) [Fintype K] : Fintype.card (V K) = q K ^ 3 := by
  rw [Fintype.card_fun]; rfl

lemma plane_card (d : V K) (hd : d ≠ 0) (r : K) :
    #{x : V K | d ⬝ᵥ x = r} ≤ q K ^2 := by
  obtain ⟨w,hw⟩ := find_unit hd
  let S : Finset (V K) := {x : V K | d ⬝ᵥ x = r}
  let enc (p : K × ↥S) := p.2.val + p.1 • w
  have val (p : K × ↥S) : d ⬝ᵥ enc p = r + p.1 := by
    unfold enc
    rw [dotProduct_add,dotProduct_smul,(mem_filter.mp p.2.property).2,hw]
    simp
  have inj : Function.Injective enc := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have h : r+a = r+b := (val (a,x)).symm.trans (by rw [he]; exact val _)
    obtain rfl := add_left_cancel h
    exact Prod.ext rfl (Subtype.ext (add_right_cancel (show x.val+a • w = y.val+a • w from he)))
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,sizeV,pow_succ'] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

lemma roots2 (u h : V K) (hh : Q h ≠ 0) (r : K) :
    #{s : K | Q (u-s • h) = r} ≤ 2 := by
  by_contra! hn
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp hn
  have eq (x y : K) (hx : Q (u-x • h) = r) (hy : Q (u-y • h) = r) (hxy : x ≠ y) :
      (x+y)*Q h = h ⬝ᵥ u + u ⬝ᵥ h := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y)*((x+y)*Q h - (h ⬝ᵥ u + u ⬝ᵥ h)) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hxy)
    simp only [Q,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hx hy ⊢
    linear_combination hx - hy
  have he := (eq a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 ab).trans
    (eq a c (mem_filter.mp ha).2 (mem_filter.mp hc).2 ac).symm
  exact bc (add_left_cancel (mul_right_cancel₀ hh he))

lemma packing (S T : Finset (V K)) (u h : V K) (hh : Q h ≠ 0) (r : K)
    (hS : ∀ x ∈ S, Q (u+x) = r) (hT : ∀ x ∈ S, ∀ s : K, x + s • h ∈ T) :
    q K * #S ≤ 2 * #T := by
  let p : Finset (K × V K) := univ ×ˢ S
  let f (z : K × V K) := z.2 + z.1 • h
  have hf (z) (hz : z ∈ p) : f z ∈ T := hT _ (mem_product.mp hz).2 _
  have hh' (b) (_hb : b ∈ T) : #{z ∈ p | f z = b} ≤ 2 := by
    apply le_trans _ (roots2 (u+b) h hh r)
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨hp,he⟩ := mem_filter.mp hz
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [← he]
      simpa [f,← add_assoc] using hS z.2 (mem_product.mp hp).2
    · intro z hz w hw e
      have he := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      unfold f at he
      rw [e] at he
      exact Prod.ext e (add_right_cancel he)
  have aux := card_le_mul_card_image_of_maps_to hf 2 hh'
  rw [show p = _ from rfl, card_product,card_univ] at aux
  exact aux

lemma sphere (u : V K) (r : K) :
    #{x : V K | Q (u+x) = r} ≤ 2 * q K ^2 := by
  let h : V K := ![1,0,0]
  have hh : Q h ≠ 0 := by simp [h,Q,dotProduct,Fin.sum_univ_succ]
  have hc := packing (univ.filter fun x : V K => Q (u+x)=r) univ u h hh r
    (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ => mem_univ _)
  rw [card_univ,sizeV] at hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q K from Fintype.card_pos)
  rw [show q K * (2*q K ^2) = 2*q K ^3 by ring]
  exact hc

variable [NeZero (2:K)]

lemma pair (u v : V K) (huv : u ≠ v) (r s : K) :
    #{x : V K | Q (u+x) = r ∧ Q (v+x) = s} ≤ 2 * q K := by
  let d := u-v
  have hd : d ≠ 0 := sub_ne_zero.mpr huv
  obtain ⟨h,ho,hh⟩ := find_dir d hd
  let a := (r-s-Q u+Q v)/2
  have hc := packing (univ.filter fun x : V K => Q (u+x)=r ∧ Q (v+x)=s)
    (univ.filter fun x : V K => d ⬝ᵥ x=a) u h hh r
    (fun _ hx => (mem_filter.mp hx).2.1) (by
      intro x hx t
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [dotProduct_add,dotProduct_smul,ho,smul_zero,add_zero]
      apply (eq_div_iff (NeZero.ne (2:K))).mpr
      simp only [d,Q,add_dotProduct,dotProduct_add,sub_dotProduct,
        dotProduct_comm x u,dotProduct_comm x v] at h₁ h₂ ⊢
      linear_combination h₁ - h₂)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q K from Fintype.card_pos)
  rw [show q K * (2*q K) = 2*q K ^2 by ring]
  exact hc.trans (Nat.mul_le_mul_left _ (plane_card d hd a))

#print axioms pair
#print axioms orth

end
end G12.Radial
