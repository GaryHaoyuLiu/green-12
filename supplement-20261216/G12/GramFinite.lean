import G12.Common
import G12.Gram

/- Actual finite abelian instantiation of G12.Gram. No packet hypotheses
remain apart from the normalization of the real function. -/
noncomputable section
namespace G12.Finite
open Finset
open scoped BigOperators ComplexConjugate
open G12.Gram
variable {G : Type} [AddCommGroup G] [Fintype G]
open scoped Classical

def cAvg (G : Type) [Fintype G] : Average G ℂ where
  run f := 𝔼 a, f a
  mulL f k := (mul_expect univ f k).symm
  mulR f k := (expect_mul univ f k).symm
  sub f g := expect_sub_distrib univ f g

def ft (f : G → ℝ) (i : AddChar G ℂ) : ℂ := 𝔼 z, (f z : ℂ) * conj (i z)
def unit (w : ℂ) : ℂ := if w=0 then 1 else w / (‖w‖ : ℂ)

lemma unit_times (w : ℂ) : (‖w‖ : ℂ) * unit w = w := by
  by_cases hw : w=0
  · simp [hw]
  · unfold unit
    rw [if_neg hw, mul_div_cancel₀ _ (by simpa using hw)]

lemma unit_back (w : ℂ) : conj (unit w) * unit w = 1 := by
  by_cases hw : w=0
  · simp [unit, hw]
  · have ha : ‖unit w‖=1 := by simp [unit, hw]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    simp

def packet (f : G → ℝ) (h : (𝔼 z, (f z : ℂ)) = 1) : Packet (AddChar G ℂ) G ℂ where
  avg := cAvg G
  f z := f z
  chi i z := i z
  bar i z := conj (i z)
  phase i := unit (ft f i)
  back i := conj (unit (ft f i))
  mag i := (‖ft f i‖ : ℂ)
  i0 := zero_add
  addC := add_comm
  phase0 := by simp [ft, h, unit]
  back0 := by simp [ft, h, unit]
  phaseInv i := unit_back _
  zeroChi := AddChar.zero_apply
  zeroBar z := by simp
  addChi := AddChar.add_apply
  addBar i j z := by simp [AddChar.add_apply]
  invChi i z := by rw [← i.inv_apply_eq_conj z, mul_inv_cancel₀ (by intro hz; have hz' := i.norm_apply z; simp [hz] at hz')]
  orth i j := by
    have hi := AddChar.wInner_cWeight_eq_boole i j
    rw [RCLike.wInner_cWeight_eq_expect] at hi
    simpa only [cAvg, RCLike.inner_apply, mul_comm] using hi
  ft i := (unit_times _).symm
  ftBar i := by
    have hi := congrArg (starRingEnd ℂ) (unit_times (ft f i)).symm
    simpa [cAvg, ft, Fintype.expect_eq_sum_div_card, map_sum] using hi
  unitMass := h

def q (f : G → ℝ) (i j : AddChar G ℂ) (a z : G) : ℂ :=
  unit (ft f i) * ((i+j) a * conj (j z)) -
  unit (ft f j) * ((j+i) a * conj (i z))

def gram (f : G → ℝ) (i j k l : AddChar G ℂ) : ℂ :=
  𝔼 z, 𝔼 a, conj (q f i j a z) * q f k l a z * (f z : ℂ)

lemma gram_eq (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (i j k l : AddChar G ℂ) :
    gram f i j k l = gram2 (packet f hf) i j k l := by
  simp [gram, q, gram2, G12.Gram.inner, col, colConj, bare, bareConj, packet, cAvg]

theorem finiteCross (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h j k : AddChar G ℂ) (hh : h=j+k) :
    gram f 0 h j k = ((‖ft f j‖ : ℂ) - (‖ft f k‖ : ℂ)) *
      (1 + conj (unit (ft f h)) * unit (ft f j) * unit (ft f k)) := by
  rw [gram_eq f hf]
  exact G12.Gram.crossed (packet f hf) h j k hh

theorem finiteOff (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (i j k l : AddChar G ℂ) (hh : i+j≠k+l) :
    gram f i j k l = 0 := by
  rw [gram_eq f hf]
  exact G12.Gram.offMomentum (packet f hf) i j k l hh

theorem finiteFirst (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h : AddChar G ℂ) :
    gram f 0 h 0 h = 2 * (1 - (‖ft f h‖ : ℂ)) := by
  rw [gram_eq f hf]
  exact G12.Gram.normFirst (packet f hf) h

#print axioms finiteCross
#print axioms finiteOff
#print axioms finiteFirst
end G12.Finite

