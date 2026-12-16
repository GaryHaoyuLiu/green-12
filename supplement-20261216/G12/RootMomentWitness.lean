import Std.Tactic
namespace G12.RootMomentWitness

def mem (S : List Nat) (x : Nat) : Bool := S.contains x
def count2 (n : Nat) (S : List Nat) (s : Nat) : Nat :=
  (S.filter fun x => mem S ((x+s)%n)).length
def count3 (n : Nat) (S : List Nat) (s v : Nat) : Nat :=
  (S.filter fun x => mem S ((x+s)%n) && mem S ((x+v)%n)).length

def E3 (n : Nat) (S : List Nat) : Nat := ((List.range n).map
  fun s => (count2 n S s)^3).sum
def D3 (n : Nat) (S : List Nat) (s : Nat) : Nat := ((List.range n).map
  fun v => (count3 n S s v)^3).sum

def old (n : Nat) (S : List Nat) : Rat :=
  (n:Rat)^6*(E3 n S:Rat)^4 / (S.length:Rat)^22
def new (n : Nat) (S : List Nat) : Rat :=
  (n:Rat)^6/(S.length:Rat)^15 *
    ((List.range n).map fun s => if count2 n S s=0 then 0
      else (D3 n S s:Rat)^3/(count2 n S s:Rat)^4).sum

def A12 : List Nat := [0,1,2,3,4,6,8,10]
def A4 : List Nat := [0,1,2]

theorem a12_old : old 12 A12 = 1126748524055625/1125899906842624 := by decide +kernel
theorem a12_new : new 12 A12 = 11689380047475531/10559709673160704 := by decide +kernel
theorem a4_old : old 4 A4 = 342102016/387420489 := by decide +kernel
theorem a4_new : new 4 A4 = 33560576/43046721 := by decide +kernel
theorem separated_old : ((old 12 A12)^5 * old 4 A4) < (1:Rat) := by decide +kernel
theorem separated_new : (1:Rat) < ((new 12 A12)^5 * new 4 A4) := by decide +kernel
theorem density : ((A12.length:Rat)/12)^5 * ((A4.length:Rat)/4)
    = (8:Rat)/81 := by decide +kernel
theorem below77 : (8:Rat)/81 < 10/77 := by decide +kernel

#print axioms separated_old
#print axioms separated_new
#print axioms density
#print axioms below77
end G12.RootMomentWitness

