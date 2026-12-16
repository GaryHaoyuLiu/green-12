import G12.Cyclic

/- Type-orbit reduction for Green #12. The group acts on each vertex class separately.
Only *one* edge is rooted in the transitivity assertion, not an arbitrary flag. -/
noncomputable section
namespace G12.TypeOrbit
open Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}

def ET (A : Finset G) : Prop :=
  ∀ x a y b : G, x+a ∈ A → y+b ∈ A →
    ∃ r c : Equiv.Perm G, r x = y ∧ c a = b ∧
      ∀ i j, (r i + c j ∈ A ↔ i+j ∈ A)

def hist {D : Type} (w : Fin k → D) (d : D) : Fin (k+1) :=
  ⟨Fintype.card {i // w i = d}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le (fun i => w i = d))⟩

theorem same_type {D : Type} (s t : Fin k → D) (h : hist s = hist t) :
    ∃ σ : Equiv.Perm (Fin k), s ∘ σ = t := by
  let e := fun d => Fintype.equivOfCardEq (α:={i // t i = d}) (β:={i // s i = d})
      (congrArg Fin.val (congrFun h.symm d))
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem reindex {D : Type} (s : Fin k → D) (σ : Equiv.Perm (Fin k)) :
    hist (s ∘ σ) = hist s := by
  funext d
  apply Fin.ext
  change Fintype.card {i // s (σ i) = d} = Fintype.card {i // s i = d}
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv σ (fun _ => Iff.rfl)

abbrev Word (A : Finset G) (k : ℕ) := Fin k → ↥A
def forget (A : Finset G) (k : ℕ) : Word A k ↪ (Fin k → G) :=
  ⟨fun w i => (w i).val, fun _ _ h => funext fun i => Subtype.ext (congrFun h i)⟩

def orbit (A : Finset G) (k : ℕ) (d : ↥A → Fin (k+1)) :=
  ((univ : Finset (Word A k)).filter fun w => hist w = d).map (forget A k)

lemma mem_orbit {A : Finset G} {d : ↥A → Fin (k+1)} {u : Fin k → G} :
    u ∈ orbit A k d ↔ ∃ w : Word A k, hist w = d ∧ forget A k w = u := by
  simp [orbit]

theorem orbit_bound (A : Finset G) (k : ℕ) :
    ∃ d, A.card^k ≤ (k+1)^A.card * (orbit A k d).card := by
  obtain ⟨d,_,hd⟩ := exists_max_image univ (fun d => (orbit A k d).card) univ_nonempty
  refine ⟨d,?_⟩
  have hu := sum_card_fiberwise_eq_card_filter (univ : Finset (Word A k))
    (univ : Finset (↥A → Fin (k+1))) hist
  have hl := sum_le_sum hd
  simp only [orbit, card_map] at hl
  rw [hu,sum_const,nsmul_eq_mul] at hl
  simpa [Word, Fintype.card_fun, orbit] using hl

variable {A : Finset G} {d : ↥A → Fin (k+1)}

theorem stable (σ : Equiv.Perm (Fin k)) (u : Fin k → G) :
    u ∘ σ ∈ orbit A k d ↔ u ∈ orbit A k d := by
  rw [mem_orbit,mem_orbit]
  constructor
  · rintro ⟨w,h,hw⟩
    refine ⟨w ∘ σ.symm, (reindex _ _).trans h, ?_⟩
    funext i
    exact (congrFun hw (σ.symm i)).trans (by simp)
  · rintro ⟨w,h,rfl⟩
    exact ⟨w ∘ σ, (reindex _ _).trans h, rfl⟩

theorem orbit_et (A : Finset G) (k : ℕ) (d : ↥A → Fin (k+1)) : ET (orbit A k d) := by
  intro x a y b h g
  obtain ⟨w,hw,ew⟩ := mem_orbit.mp h
  obtain ⟨v,hv,ev⟩ := mem_orbit.mp g
  obtain ⟨σ,hσ⟩ := same_type w v (hw.trans hv.symm)
  let perm : Equiv.Perm (Fin k → G) := (σ.symm.arrowCongr (Equiv.refl G))
  have eq : perm (x+a) = y+b := by
    rw [← ew,← ev,← hσ]
    rfl
  let z := y - perm x
  have eq' : perm x + perm a = y + b := eq
  refine ⟨perm.trans (Equiv.addRight z),perm.trans (Equiv.addRight (-z)),?_,?_,?_⟩
  · change perm x + z = y
    dsimp [z]
    abel
  · change perm a + (-z) = b
    calc
      _ = perm x + perm a - y := by dsimp [z]; abel
      _ = b := by rw [eq']; abel
  · intro i j
    change perm i + z + (perm j + -z) ∈ _ ↔ _
    rw [show perm i + z + (perm j + -z) = perm i + perm j by abel]
    exact stable σ (i+j)

abbrev Grid (D : Type) := (Fin 5 → D) × (Fin 5 → D)
def valid (A : Finset G) (p : Grid G) : Prop := ∀ i : Fin 5,
  p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A

lemma card_valid (A : Finset G) : Fintype.card {p // valid A p} = cyclicCount A := by
  rw [Fintype.card_subtype]
  unfold cyclicCount
  apply congrArg Finset.card
  ext p
  simp [valid]

lemma mem_coord {u : Fin k → G} (hu : u ∈ orbit A k d) (i : Fin k) : u i ∈ A := by
  obtain ⟨w,_,rfl⟩ := mem_orbit.mp hu
  exact (w i).property

theorem orbit_count (A : Finset G) (k : ℕ) (d : ↥A → Fin (k+1)) :
    cyclicCount (orbit A k d) ≤ (cyclicCount A)^k := by
  let F : {p // valid (orbit A k d) p} → (Fin k → {p // valid A p}) := fun p i =>
    ⟨(fun j => p.val.1 j i, fun j => p.val.2 j i),
      fun j => ⟨mem_coord (p.property j).1 i,mem_coord (p.property j).2.1 i,
        mem_coord (p.property j).2.2 i⟩⟩
  have hi : Function.Injective F := by
    intro p q hp
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun j => funext fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val (congrFun hp i))) j
    · exact funext fun j => funext fun i => congrFun (congrArg Prod.snd (congrArg Subtype.val (congrFun hp i))) j
  have hc := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fun,Fintype.card_fin,card_valid,card_valid] at hc
  exact hc

lemma poly (b d x y : ℕ) (hxy : x < y) :
    ∃ k : ℕ, b * (k+1)^d * x^k < y^k := by
  have h : (x:ℝ) < (y:ℝ) := by exact_mod_cast hxy
  have hpos : (0:ℝ) < y := lt_of_le_of_lt (Nat.cast_nonneg x) h
  let r := (x:ℝ) / y
  have hn : 0 ≤ r := by dsimp [r]; positivity
  have hl : r < 1 := (div_lt_one hpos).mpr h
  have hm := (tendsto_pow_const_mul_const_pow_of_lt_one d hn hl).const_mul ((b:ℝ)*2^d)
  rw [mul_zero] at hm
  obtain ⟨k,hk,hk'⟩ := ((Filter.eventually_ge_atTop (1:ℕ)).and
    (hm.eventually (gt_mem_nhds zero_lt_one))).exists
  have h1 : (k:ℝ)+1 ≤ 2*k := by exact_mod_cast (show k+1 ≤ 2*k by omega)
  have hx : (b:ℝ)*((k:ℝ)+1)^d*r^k < 1 := by
    calc
      _ ≤ (b:ℝ)*(2*k)^d*r^k := by gcongr
      _ = (b:ℝ)*2^d*((k:ℝ)^d*r^k) := by rw [mul_pow]; ring
      _ < 1 := hk'
  dsimp [r] at hx
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hpos _)] at hx
  exact ⟨k,by exact_mod_cast hx⟩

theorem amplify (A : Finset G)
    (bad : Fintype.card G ^5 * cyclicCount A < A.card^15) (b : ℕ) :
    ∃ k : ℕ, ∃ d : ↥A → Fin (k+1), ET (orbit A k d) ∧
      b * (Fintype.card (Fin k → G)^5 * cyclicCount (orbit A k d)) < (orbit A k d).card^15 := by
  obtain ⟨k,hk⟩ := poly b (A.card*15) _ _ bad
  obtain ⟨d,hd⟩ := orbit_bound A k
  refine ⟨k,d,orbit_et A k d,?_⟩
  rw [Fintype.card_fun,Fintype.card_fin]
  have hc := Nat.mul_le_mul_left ((Fintype.card G ^k)^5) (orbit_count A k d)
  simp only [← pow_mul,mul_comm k 5] at hc
  rw [pow_mul (Fintype.card G) 5 k,← mul_pow,← pow_mul, mul_comm 5 k, pow_mul] at hc
  have hm := Nat.pow_le_pow_left hd 15
  rw [mul_pow,← pow_mul,← pow_mul, mul_comm k 15,pow_mul A.card 15 k] at hm
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((k+1)^(A.card*15)))
  calc
    _ ≤ (k+1)^(A.card*15) * (b * (Fintype.card G^5 * cyclicCount A)^k) := by gcongr
    _ = b * (k+1)^(A.card*15) * (Fintype.card G^5 * cyclicCount A)^k := by ac_rfl
    _ < _ := lt_of_lt_of_le hk hm

def All : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
    A.card^15 ≤ Fintype.card G^5 * cyclicCount A

def Restricted : Prop := ∃ b : ℕ, 0 < b ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G), ET A →
    A.card^15 ≤ b * (Fintype.card G^5 * cyclicCount A)

theorem edge_transitive_iff : All ↔ Restricted := by
  constructor
  · intro h
    exact ⟨1, Nat.one_pos, fun G _ _ A _ => by simpa using h G A⟩
  · rintro ⟨b,_,hb⟩ G _ _ A
    by_contra! h
    obtain ⟨k,d,he,hm⟩ := amplify A h b
    exact Nat.not_lt_of_le (hb _ _ he) hm

#print axioms orbit_bound
#print axioms orbit_et
#print axioms orbit_count
#print axioms amplify
#print axioms edge_transitive_iff
end G12.TypeOrbit

