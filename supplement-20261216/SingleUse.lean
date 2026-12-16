import G12.TypeOrbit
import RadialIff
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace G12.SingleUse
open G12 G12.TypeOrbit Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G]

def power (A : Finset G) (s : ℕ) : Finset (Fin s → G) :=
  univ.map (forget A s)

lemma mem_power {A : Finset G} {s : ℕ} {w : Fin s → G} :
    w ∈ power A s ↔ ∀ i, w i ∈ A := by
  rw [power, mem_map]
  constructor
  · rintro ⟨v, _, rfl⟩ i
    exact (v i).property
  · intro h
    exact ⟨fun i => ⟨w i,h i⟩, mem_univ _, rfl⟩

lemma card_power (A : Finset G) (s : ℕ) :
    (power A s).card = A.card ^ s := by
  simp [power]

def asWord (A : Finset G) : (Fin A.card ≃ ↥A) ↪ (Fin A.card → G) :=
  ⟨fun e i => (e i).val, fun _ _ h => Equiv.ext fun i => Subtype.ext (congrFun h i)⟩

def layer (A : Finset G) : Finset (Fin A.card → G) := univ.map (asWord A)

lemma mem_layer_coord {A : Finset G} {w : Fin A.card → G} (hw : w ∈ layer A) (i) :
    w i ∈ A := by
  obtain ⟨e, _, rfl⟩ := mem_map.mp hw
  exact (e i).property

lemma card_layer (A : Finset G) : (layer A).card = A.card.factorial := by
  rw [layer,card_map,card_univ]
  let e : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm, Fintype.card_fin]

lemma count_bound {k : ℕ} (A : Finset G) (B : Finset (Fin k → G))
    (h : ∀ w ∈ B, ∀ i, w i ∈ A) : cyclicCount B ≤ (cyclicCount A)^k := by
  let F : {p // valid B p} → (Fin k → {p // valid A p}) := fun p i =>
    ⟨(fun j => p.val.1 j i, fun j => p.val.2 j i),
      fun j => ⟨h _ (p.property j).1 i,h _ (p.property j).2.1 i,
        h _ (p.property j).2.2 i⟩⟩
  have hi : Function.Injective F := by
    intro p q hp
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun j => funext fun i =>
        congrFun (congrArg Prod.fst (congrArg Subtype.val (congrFun hp i))) j
    · exact funext fun j => funext fun i =>
        congrFun (congrArg Prod.snd (congrArg Subtype.val (congrFun hp i))) j
  have hc := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fun,Fintype.card_fin,card_valid,card_valid] at hc
  exact hc

lemma score_power {k : ℕ} (A : Finset G) (B : Finset (Fin k → G))
    (h : ∀ w ∈ B, ∀ i, w i ∈ A) :
    Fintype.card (Fin k → G)^5 * cyclicCount B ≤
      (Fintype.card G^5 * cyclicCount A)^k := by
  have hc := Nat.mul_le_mul_left ((Fintype.card G ^k)^5) (count_bound A B h)
  simpa only [Fintype.card_fun,Fintype.card_fin,mul_pow,pow_right_comm] using hc

def overhead : ℕ := ⌈Real.exp 1⌉₊

lemma selfpow_le (m : ℕ) : m^m ≤ overhead^m * m.factorial := by
  have h := Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg m) m
  have ht : Real.exp (m:ℝ) ≤ (overhead:ℝ)^m := by
    rw [← mul_one (m:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg 1) (Nat.le_ceil _) _
  have h' := (div_le_iff₀ (show 0 < (m.factorial:ℝ) by exact_mod_cast Nat.factorial_pos m)).mp
    (h.trans ht)
  exact_mod_cast h'

def score (A : Finset G) : ℕ := Fintype.card G^5 * cyclicCount A

theorem lift_from_layer (A : Finset G) (b : ℕ) (hb : 0 < b)
    (h : (layer A).card^15 ≤ b * score (layer A)) :
    A.card^15 ≤ (overhead^15*b) * score A := by
  by_cases hk : A.card=0
  · simp [hk]
  let k := A.card
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hB : b ≤ b^k := by
    simpa using Nat.pow_le_pow_right hb (show 1 ≤ k from hk0)
  have hN : score (layer A) ≤ (score A)^k :=
    score_power A (layer A) fun _ hw i => mem_layer_coord hw i
  have hF : (k^15)^k ≤ ((overhead^15)^k)*(layer A).card^15 := by
    change (k^15)^k ≤ ((overhead^15)^k)*(layer A).card^15
    rw [card_layer]
    change (k^15)^k ≤ ((overhead^15)^k)*k.factorial^15
    rw [pow_right_comm k 15 k,pow_right_comm overhead 15 k,← mul_pow]
    exact Nat.pow_le_pow_left (selfpow_le k) 15
  by_contra! hbad
  have hab : (((overhead^15*b) * score A)^k) < (k^15)^k :=
    Nat.pow_lt_pow_left hbad hk
  apply (Nat.not_lt_of_ge _ hab)
  calc
    (k^15)^k ≤ ((overhead^15)^k)*(layer A).card^15 := hF
    _ ≤ ((overhead^15)^k)*(b*score (layer A)) := Nat.mul_le_mul_left _ h
    _ ≤ ((overhead^15)^k)*(b^k*(score A)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hB hN)
    _ = (((overhead^15*b)*score A)^k) := by simp only [mul_pow,mul_assoc]

def Tests : Prop := ∃ b : ℕ, 0 < b ∧
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
       (layer A).card^15 ≤ b * score (layer A)

theorem single_use_iff : G12.TypeOrbit.All ↔ Tests := by
  constructor
  · intro h
    exact ⟨1, by decide, fun G _ _ A => by simpa [score] using h _ (layer A)⟩
  · rintro ⟨b,hb,h⟩
    apply G12.TypeOrbit.edge_transitive_iff.mpr
    exact ⟨overhead^15*b, by
      have ho : 0 < overhead := by
        have hh := selfpow_le 1
        simpa using hh
      exact Nat.mul_pos (Nat.pow_pos ho) hb,
      fun G _ _ A _ => lift_from_layer A b hb (h G A)⟩

#print axioms card_layer
#print axioms lift_from_layer
#print axioms single_use_iff
def RadialTests : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G)
    (ha : A.Nonempty), ∃ (p : ℕ) (_ : Fact p.Prime), 2 < p ∧ A.card ≤ p ∧
      ∃ e : Fin A.card ≃ ↥A, let D := G12.Radial.score (G12.Radial.table (p:=p) A ha e)
        (layer D).card^15 ≤ b * score (layer D)

theorem radial_single_use_iff : G12.Critical.GreenAll ↔ RadialTests := by
  constructor
  · intro h
    obtain ⟨b, _, he⟩ := G12.Radial.green_to_radial h
    refine ⟨1, by decide, ?_⟩
    intro G _ _ A ha
    obtain ⟨p, fp, hp, hm, e, _⟩ := he G A ha
    letI : Fact p.Prime := fp
    refine ⟨p, fp, hp, hm, e, ?_⟩
    simpa [score,cyclic_eq] using h _ (layer (G12.Radial.score (G12.Radial.table (p:=p) A ha e)))
  · rintro ⟨b,hb,h⟩
    apply G12.Radial.radial_to_green
    have ho : 0 < overhead := by
      have hh := selfpow_le 1
      simpa using hh
    refine ⟨overhead^15*b, Nat.mul_pos (Nat.pow_pos ho) hb, ?_⟩
    intro G _ _ A ha
    obtain ⟨p, fp, hp, hm, e, hh⟩ := h G A ha
    letI : Fact p.Prime := fp
    refine ⟨p, fp, hp, hm, e, ?_⟩
    simpa [score,cyclic_eq] using lift_from_layer _ b hb hh

#print axioms radial_single_use_iff
end G12.SingleUse
