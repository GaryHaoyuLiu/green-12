import Std

/- Algebraic part of the Fourier rung Gram calculation (sixth.md §§1,2).
The character packet lists its assumptions explicitly. There is no postulated
Gram formula. The two means are in the independent variables a,z=a+b.
The finite abelian group instantiation and the spectral estimates are separate. -/
namespace G12.Gram
open Lean.Grind

variable {R G I : Type} [CommRing R] [Add I] [Zero I] [DecidableEq I]

structure Average (G R : Type) [CommRing R] where
  run : (G → R) → R
  mulL (f : G → R) (k : R) : run (fun x => k * f x) = k * run f
  mulR (f : G → R) (k : R) : run (fun x => f x * k) = run f * k
  sub (f g : G → R) : run (fun x => f x - g x) = run f - run g

structure Packet (I G R : Type) [CommRing R] [Add I] [Zero I] [DecidableEq I] where
  avg : Average G R
  f : G → R
  chi : I → G → R
  bar : I → G → R
  phase : I → R
  back : I → R
  mag : I → R
  i0 (i : I) : 0 + i = i
  addC (i j : I) : i + j = j + i
  phase0 : phase 0 = 1
  back0 : back 0 = 1
  phaseInv (i : I) : back i * phase i = 1
  zeroChi (z : G) : chi 0 z = 1
  zeroBar (z : G) : bar 0 z = 1
  addChi (i j : I) (z : G) : chi (i+j) z = chi i z * chi j z
  addBar (i j : I) (z : G) : bar (i+j) z = bar i z * bar j z
  invChi (i : I) (z : G) : chi i z * bar i z = 1
  orth (i j : I) : avg.run (fun x => bar i x * chi j x) = if i=j then 1 else 0
  ft (i : I) : avg.run (fun z => f z * bar i z) = mag i * phase i
  ftBar (i : I) : avg.run (fun z => f z * chi i z) = mag i * back i
  unitMass : avg.run f = 1

variable (P : Packet I G R)

def inner (P : Packet I G R) (X Y : G → G → R) :=
  P.avg.run (fun z => P.avg.run (fun a => (X a z * Y a z) * P.f z))

def bare (P : Packet I G R) (i j : I) (a z : G) :=
  P.chi (i+j) a * P.bar j z

def bareConj (P : Packet I G R) (i j : I) (a z : G) :=
  P.bar (i+j) a * P.chi j z

theorem bareInner (i j k l : I) :
    inner P (bareConj P i j) (bare P k l) =
     (if i+j=k+l then 1 else 0) * P.avg.run (fun z => P.f z * (P.chi j z * P.bar l z)) := by
  unfold inner bareConj bare
  rw [← P.avg.mulL]
  congr 1
  funext z
  rw [← P.orth, ← P.avg.mulR]
  congr 1
  funext a
  grind

def col (P : Packet I G R) (i j : I) (a z : G) := P.phase i * bare P i j a z
def colConj (P : Packet I G R) (i j : I) (a z : G) := P.back i * bareConj P i j a z

theorem colInner (i j k l : I) :
    inner P (colConj P i j) (col P k l) =
    (P.back i * P.phase k) * ((if i+j=k+l then 1 else 0) *
      P.avg.run (fun z => P.f z * (P.chi j z * P.bar l z))) := by
  rw [← bareInner]
  unfold inner colConj col
  rw [← P.avg.mulL]
  congr 1
  funext z
  rw [← P.avg.mulL]
  congr 1
  funext a
  grind

/-- Twice the negative-column Gram entry, so no square roots are needed. -/
def gram2 (P : Packet I G R) (i j k l : I) :=
  inner P (fun a z => colConj P i j a z - colConj P j i a z)
    (fun a z => col P k l a z - col P l k a z)

theorem four (i j k l : I) :
    gram2 P i j k l =
       (inner P (colConj P i j) (col P k l) - inner P (colConj P i j) (col P l k))
      -(inner P (colConj P j i) (col P k l) - inner P (colConj P j i) (col P l k)) := by
  unfold gram2 inner
  simp only [← P.avg.sub]
  congr 1
  funext z
  congr 1
  funext a
  grind

theorem offMomentum (i j k l : I) (ne : i+j ≠ k+l) : gram2 P i j k l = 0 := by
  rw [four]
  simp only [colInner, P.addC j i, P.addC l k, if_neg ne]
  grind

theorem normCol (i j : I) : inner P (colConj P i j) (col P i j) = 1 := by
  rw [colInner, P.phaseInv, if_pos rfl]
  simp only [P.invChi, Semiring.mul_one, P.unitMass]

theorem crossed (h j k : I) (hh : h=j+k) :
    gram2 P 0 h j k = (P.mag j - P.mag k) * (1 + P.back h * P.phase j * P.phase k) := by
  have r1 : P.avg.run (fun z => P.f z * (P.chi h z * P.bar k z)) =
      P.mag j * P.back j := by
    rw [← P.ftBar]
    congr 1
    funext z
    rw [hh, P.addChi, Semiring.mul_assoc (P.chi j z), P.invChi, Semiring.mul_one]
  have r2 : P.avg.run (fun z => P.f z * (P.chi h z * P.bar j z)) =
      P.mag k * P.back k := by
    rw [← P.ftBar]
    congr 1
    funext z
    rw [hh, P.addC j k, P.addChi, Semiring.mul_assoc (P.chi k z), P.invChi, Semiring.mul_one]
  have hzero : h + 0 = h := by rw [P.addC, P.i0]
  have hj : h=k+j := hh.trans (P.addC j k)
  rw [four]
  simp only [colInner, P.i0, hzero, if_pos hh, if_pos hj, P.back0,
    P.zeroChi, Semiring.one_mul, r1, r2, P.ft]
  have hj' := P.phaseInv j
  have hk' := P.phaseInv k
  grind

theorem normFirst (h : I) : gram2 P 0 h 0 h = 2 * (1 - P.mag h) := by
  have hm : P.mag 0 = 1 := by
    have eq := P.ft 0
    simp only [P.zeroBar, Semiring.mul_one, P.unitMass, P.phase0] at eq
    exact eq.symm
  rw [crossed P h 0 h (P.i0 h).symm, hm, P.phase0, Semiring.mul_one, P.phaseInv]
  grind

/-- The exchange summand is exactly the difference of two outer products. -/
theorem swap (a b a' b' : R) :
    (a+b)*(a'+b')-(a-b)*(a'-b') = 2*(a*b'+b*a') := by grind

/-- Matrix entries after one ordered Fourier pair (i,j) is exchanged.
p,q are the active rungs in coordinates (a,z=a+b) and (c,w=c+d).
Neither the group law nor the choice of a finite enumeration is axiomatized:
the only input about synthesis is the two Fourier inversion sums below. -/
def sumL (I : List G) (f : G → R) : R :=
  I.foldr (fun x s => f x + s) 0

theorem mulSumL (L : List G) (f : G → R) (r : R) :
    r * sumL L f = sumL L (fun x => r * f x) := by
  induction L with
  | nil => exact Semiring.mul_zero _
  | cons x xs ih =>
    change r * (f x + sumL xs f) = r * f x + sumL xs (fun i => r * f i)
    rw [Semiring.left_distrib, ih]

theorem sumLMul (L : List G) (f : G → R) (r : R) :
    sumL L f * r = sumL L (fun x => f x * r) := by
  induction L with
  | nil => exact Semiring.zero_mul _
  | cons x xs ih =>
    change (f x + sumL xs f) * r = f x * r + sumL xs (fun i => f i * r)
    rw [Semiring.right_distrib, ih]

theorem exchangeEntry (L : List I) (a z c w : G) (wad wcb : R)
    (hi : wad = sumL L (fun i => P.mag i * P.phase i *
      (P.chi i a * P.bar i c * P.chi i w)))
    (hj : wcb = sumL L (fun j => P.mag j * P.back j *
      (P.bar j c * P.chi j a * P.bar j z))) :
    wad * wcb = sumL L (fun i => sumL L (fun j =>
       P.mag i * P.mag j * col P i j a z * colConj P j i c w)) := by
  rw [hi, hj, sumLMul]
  congr 1
  funext i
  rw [mulSumL]
  congr 1
  funext j
  unfold col colConj bare bareConj
  rw [P.addChi, P.addBar]
  grind

/-- The positive scalar matrix that results after block trace Hölder. -/
abbrev Two (R : Type) := R × R × R × R
def mm (x y : Two R) : Two R :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def tr (x : Two R) := x.1+x.2.2.2
def tr5 (x : Two R) := tr (mm x (mm x (mm x (mm x x))))

set_option maxHeartbeats 1000000 in
theorem scalarBlockTrace (a b c : R) :
    tr5 (a,b,b,c) = a^5+c^5+5*b^2*(a+c)*(a^2+c^2+b^2) := by
  unfold tr5 tr mm
  grind

#print axioms exchangeEntry
#print axioms bareInner
#print axioms crossed
#print axioms offMomentum
#print axioms normFirst
#print axioms scalarBlockTrace
end G12.Gram

