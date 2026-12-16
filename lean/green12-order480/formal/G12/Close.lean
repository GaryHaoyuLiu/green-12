import G12.Cross
import G12.CrossPower
import G12.Bridge
import G12.QConnect

noncomputable section
namespace G12.Finite
open Finset G12.Deficit
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma b_bound [LinearOrder (Dual G)] (f : G → ℝ) (hn : ∀ z, 0 ≤ f z)
    (hf : (𝔼 z, (f z : ℂ)) = 1) (hub : ∀ z, f z ≤ 7) :
    4*27^9*(∑ i, crossDiag f i^5)^4 ≤ 4^9*6^3*X (u f)^9*deficit (u f) := by
  have hu (i : Dual G) : 0 ≤ u f i := by unfold u; split <;> simp
  exact Cross.power (u f) (crossDiag f) hu (fun _ => Real.sqrt_nonneg _) (u_sq_bound f hn hf hub)
    (fun i => (Cross.cross_rows f hn hf i).1) (fun i => (Cross.cross_rows f hn hf i).2)

theorem seventh (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (hub : ∀ z, f z ≤ 7) : 1 ≤ ((transfer f)^5).trace.re := by
  rcases le_total (21/200) (X (u f)) with hx | hx
  · exact (transfer_large f hn hf hub hx).le
  · letI : LinearOrder (Dual G) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    exact small_given_AB f hn hf hub hx (Cross.a_bound f hn hf) (b_bound f hn hf hub)

end G12.Finite
#print axioms G12.Finite.b_bound
#print axioms G12.Finite.seventh
