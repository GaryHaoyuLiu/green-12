import G12.SliceBase
noncomputable section
namespace G12.Chrom
open G12.Slice
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
set_option linter.unusedSectionVars false

abbrev V := Fin 5 → ℝ
def hit (u : V) := u 0 * u 1 * u 2 * u 3 * u 4
def mix (u v : V) : V := fun i => u i + v i - 1
def val (a : I → V) := av fun x => hit (a x)
structure Law (a : I → V) (D X : ℝ) : Prop where
  unit : ∀ i, (av fun x => a x i)=1
  adj : ∀ i, (av fun x => a x i * a x (i+1))=1+D
  far : ∀ i, (av fun x => a x i * a x (i+2))=1
  tri : ∀ i, (av fun x => a x i * a x (i+1) * a x (i+2))=1+2*D+X

variable {a : I → V} {D X : ℝ}
def cen (a : I → V) (x : I) : V := fun i => a x i - 1

lemma Law.cunit (ha : Law a D X) (i : Fin 5) : (av fun x => cen a x i) = 0 := by
  simp [cen, minus, ha.unit]
lemma Law.cadj (ha : Law a D X) (i : Fin 5) :
    (av fun x => cen a x i * cen a x (i+1)) = D := by
  simp only [cen, mul_sub, sub_mul, mul_one, one_mul,minus,ha.unit,ha.adj,const]; ring
lemma Law.cfar (ha : Law a D X) (i : Fin 5) :
    (av fun x => cen a x i * cen a x (i+2)) = 0 := by
  simp only [cen,mul_sub,sub_mul,mul_one,one_mul,minus,ha.unit,ha.far,const]; ring
lemma Law.ctri (ha : Law a D X) (i : Fin 5) :
    (av fun x => cen a x i * cen a x (i+1) * cen a x (i+2)) = X := by
  have k := ha.adj (i+1)
  rw [show i+1+1=i+2 by rw [add_assoc]; rfl] at k
  simp only [cen,mul_sub,sub_mul,mul_one,one_mul,minus,ha.unit,ha.tri,ha.adj,ha.far,k,const]; ring

def picked (u v : V) (i : Fin 5) :=
  (u i - 1) * (v (i+1) * v (i+2) * v (i+3) * v (i+4) - 1) +
  ((u i - 1)*(u (i+1) - 1)) * (v (i+2) * v (i+3) * v (i+4) - 1) +
  ((u i - 1)*(u (i+2) - 1)) * (v (i+1) * v (i+3) * v (i+4) - 1) +
  ((u i - 1)*(u (i+1) - 1)*(u (i+2) - 1)) * (v (i+3) * v (i+4) - 1) +
  ((u i - 1)*(u (i+2) - 1)*(u (i+4) - 1)) * (v (i+1) * v (i+3) - 1) +
  ((u i - 1)*(u (i+1) - 1)*(u (i+2) - 1)*(u (i+3) - 1)) * (v (i+4) - 1)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma expand (u v : V) : hit (mix u v) =
    hit u + hit v - 1 + ∑ i, picked u v i := by
  rw [show (∑ i, picked u v i) = picked u v 0 + picked u v 1 + picked u v 2 + picked u v 3 + picked u v 4 from by
    rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} from by decide]
    simp [add_assoc]]
  unfold hit mix picked
  have p (a b : ℝ) : a+b-1 = a-1+b := by ring
  simp only [p]
  let t : V := fun i => u i - 1
  have hu (i : Fin 5) : u i - 1 = t i := rfl
  simp only [hu]
  have z : u 0*u 1*u 2*u 3*u 4=(t 0+1)*(t 1+1)*(t 2+1)*(t 3+1)*(t 4+1) := by simp [t]
  rw [z]
  simp only [show (0:Fin 5)+1=1 from rfl,
    show (0:Fin 5)+2=2 from rfl,
    show (0:Fin 5)+3=3 from rfl,
    show (0:Fin 5)+4=4 from rfl,
    show (1:Fin 5)+1=2 from rfl,
    show (1:Fin 5)+2=3 from rfl,
    show (1:Fin 5)+3=4 from rfl,
    show (1:Fin 5)+4=0 from rfl,
    show (2:Fin 5)+1=3 from rfl,
    show (2:Fin 5)+2=4 from rfl,
    show (2:Fin 5)+3=0 from rfl,
    show (2:Fin 5)+4=1 from rfl,
    show (3:Fin 5)+1=4 from rfl,
    show (3:Fin 5)+2=0 from rfl,
    show (3:Fin 5)+3=1 from rfl,
    show (3:Fin 5)+4=2 from rfl,
    show (4:Fin 5)+1=0 from rfl,
    show (4:Fin 5)+2=1 from rfl,
    show (4:Fin 5)+3=2 from rfl,
    show (4:Fin 5)+4=3 from rfl]
  ring

lemma pick_av {b : J → V} {E Y : ℝ} (ha : Law a D X) (hb : Law b E Y) (i : Fin 5) :
    (av fun x => av fun y => picked (a x) (b y) i) = D*(2*E+Y)+X*E := by
  have h1 := ha.cunit i
  have h2 := ha.cadj i
  have h3 := ha.cfar i
  have h4 := ha.ctri i
  unfold cen at h1 h2 h3 h4
  have h5 := hb.tri (i+2)
  have h6 := hb.adj (i+3)
  have h7 := hb.far (i+1)
  rw [add_assoc,show (2:Fin 5)+1=3 from rfl, add_assoc, show (2:Fin 5)+2=4 from rfl] at h5
  rw [add_assoc,show (3:Fin 5)+1=4 from rfl] at h6
  rw [add_assoc,show (1:Fin 5)+2=3 from rfl] at h7
  simp only [picked,plus,left,right,minus,const,h1,h2,h3,h4,h5,h6,h7,hb.unit]
  ring

theorem split {b : J → V} {E Y : ℝ} (ha : Law a D X) (hb : Law b E Y) :
    (av fun x => av fun y => hit (mix (a x) (b y))) =
      val a + val b - 1 + 5 * (D * (2*E+Y) + X*E) := by
  have step {K : Type} [Fintype K] [Nonempty K] (f : K → Fin 5 → ℝ) :
      (av fun x => ∑ i, f x i) = ∑ i, av fun x => f x i := by
    simp only [av,Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_comm,Finset.sum_div]
  simp only [expand, plus, minus, const, step, pick_av ha hb,val]
  simp; ring
#print axioms split
end G12.Chrom

