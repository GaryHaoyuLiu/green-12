import G12.Ordered

/- Projection gain on unordered frequency pairs. -/
noncomputable section
namespace G12.Projection
open Finset
open scoped BigOperators ComplexConjugate ComplexOrder
variable {ι : Type} [Fintype ι] [LinearOrder ι]

open G12.Finite

variable [AddCommGroup ι]

def entry (u : ι → ℝ) (F α : ι → ℂ) (i j k l : ι) : ℂ :=
  if i+j=k+l then (Real.sqrt (u i * u j):ℂ) * (Real.sqrt (u k * u l):ℂ) *
    ((α k * (conj (α i)*F (i-k) - conj (α j)*F (j-k)) -
      α l * (conj (α i)*F (i-l) - conj (α j)*F (j-l))) / 2)
  else 0

def d (u : ι → ℝ) (e : E ι) := u e.1.1 * u e.1.2
def R (u : ι → ℝ) (F α : ι → ℂ) : Matrix (E ι) (E ι) ℂ :=
  Matrix.of fun e e' => entry u F α e.1.1 e.1.2 e'.1.1 e'.1.2


end G12.Projection

