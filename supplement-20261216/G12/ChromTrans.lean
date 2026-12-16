import G12.ChromMom
noncomputable section
namespace G12.Chrom
open G12.Slice Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

abbrev P (I : Type) := Fin 5 → I
def q (W : I → J → ℝ) (a b c : J) := av fun t => W t a * W t b * W t c
def lines (W : I → J → ℝ) (x : P J) : V :=
  fun i => q W (x i) (x (i+1)) (x (i+2))
def T (W : I → J → ℝ) := val (lines W)
def grid (W : I → J → ℝ) (x : P J) (y : P I) : V :=
  fun i => W (y (i+1)) (x i) * W (y (i+1)) (x (i+1)) * W (y (i+1)) (x (i+2))
lemma avAB (f : I × J → ℝ) : av f = av fun x => av fun y => f (x,y) := by
  simpa [av] using (expect_product (univ : Finset I) (univ : Finset J) f)
lemma hit_eq (v : V) : hit v = ∏ i,v i := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} from by decide]
  simp [hit,mul_assoc]
def rot (s : Fin 5) : P I ≃ P I where
  toFun x := fun i => x (s+i)
  invFun x := fun i => x (-s+i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
lemma split_rows (W : I → J → ℝ) (x : P J) :
    (av fun y => hit (grid W x y)) = hit (lines W x) := by
  let F := fun (i : Fin 5) t => W t (x i) * W t (x (i+1)) * W t (x (i+2))
  have row : (av fun y : P I => ∏ i, F i (y i)) = ∏ i, av (F i) := by
    simp only [av,Fintype.expect_eq_sum_div_card,prod_div_distrib,
      Fintype.prod_sum F,prod_const,card_univ,P,Fintype.card_fun,Nat.cast_pow]
  rw [hit_eq]
  change _ = ∏ i,av (F i)
  rw [←row]
  refine Fintype.expect_equiv (rot 1) _ _ fun y => ?_
  rw [hit_eq]
  apply prod_congr rfl; intro i _
  simp only [grid,rot,Equiv.coe_fn_mk,F,add_comm i 1]

lemma grid_swap (W : I → J → ℝ) (x : P J) (y : P I) :
    hit (grid W x y) = hit (grid (fun j i => W i j) y x) := by
  unfold hit grid
  simp only [show (0:Fin 5)+1=1 from rfl,
    show (0:Fin 5)+2=2 from rfl,
    show (1:Fin 5)+1=2 from rfl,
    show (1:Fin 5)+2=3 from rfl,
    show (2:Fin 5)+1=3 from rfl,
    show (2:Fin 5)+2=4 from rfl,
    show (3:Fin 5)+1=4 from rfl,
    show (3:Fin 5)+2=0 from rfl,
    show (4:Fin 5)+1=0 from rfl,
    show (4:Fin 5)+2=1 from rfl]
  ring
theorem swap (W : I → J → ℝ) : T W = T (fun j i => W i j) := by
  unfold T val
  simp_rw [←split_rows]
  rw [Slice.comm]
  exact cong fun _ => cong fun _ => grid_swap .. 

abbrev quad (I : Type) := I × I

lemma pair_av (F : P (I×J) → ℝ) :
   av F = av fun x : P I => av fun y : P J => F fun i => (x i,y i) := by
  let e : P (I×J) ≃ (P I × P J) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← avAB (fun z : P I × P J => F fun i => (z.1 i,z.2 i))]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

variable {G : Type} [AddCommGroup G] [Fintype G]
def cay (u : G → ℝ) (s t : G) := u (s+t)
def block (u v : G → ℝ) (a b c d e f : G) (x y : G) :=
  (u (x+a)+v (y+d)-1)*(u (x+b)+v (y+e)-1)*(u (x+c)+v (y+f)-1)

def Separate (u v : G → ℝ) : Prop :=
  ∀ a b c d e f,
    (av fun x => block u v a b c d e f x x) =
    q (cay u) a b c + q (cay v) d e f - 1

lemma joint {u v : G → ℝ} (h : Separate u v) (a b c d e f : G) :
    (av fun x => av fun y => block u v a b c d e f x y) =
    q (cay u) a b c + q (cay v) d e f - 1 := by
  unfold Separate at h
  have sh (x : G) :
      (av fun y => block u v a b c (x+d) (x+e) (x+f) y y) =
      av fun y => block u v a b c d e f y (y+x) := by
    simp only [block,add_assoc]
  have tv (x : G) : q (cay v) (x+d) (x+e) (x+f) = q (cay v) d e f := by
    refine Fintype.expect_equiv (Equiv.addRight x) _ _ fun y => ?_
    simp only [cay,Equiv.coe_addRight,add_assoc]
  calc
    _ = av fun y => av fun x => block u v a b c d e f y (y+x) := by
      apply cong; intro y
      symm
      exact Fintype.expect_equiv (Equiv.addLeft y) _ _ fun _ => rfl
    _ = _ := by rw [Slice.comm]; simp only [←sh, h, tv, const]

def diag (u v : G → ℝ) (s t : quad G) :=
  u (s.1+t.1) + v (s.1+t.1) - 1
def half (u v : G → ℝ) (s t : quad G) :=
  u (s.1+t.1) + v (s.1+t.2) - 1
def sep (u v : G → ℝ) (s t : quad G) :=
  u (s.1+t.1) + v (s.2+t.2) - 1

lemma d_half {u v : G → ℝ} (h : Separate u v) :
    q (fun j i => diag u v i j) = q (fun j i => half u v i j) := by
  funext a b c
  unfold q; rw [avAB,avAB]
  simp only [diag,half,const,add_comm a.1,add_comm b.1,add_comm c.1]
  exact (h a.1 b.1 c.1 a.1 b.1 c.1).trans (joint h ..).symm

lemma half_sep {u v : G → ℝ} (h : Separate u v) :
    q (half u v) = q (sep u v) := by
  funext a b c
  unfold q; rw [avAB,avAB]
  simp only [half,sep,const]
  exact (h a.1 b.1 c.1 a.2 b.2 c.2).trans (joint h ..).symm

lemma t_diag (u v : G → ℝ) :
    T (cay fun i => u i + v i - 1) = T (diag u v) := by
  unfold T val
  rw [pair_av (fun x => hit (lines (diag u v) x))]
  have he (a b c : quad G) : q (diag u v) a b c =
      q (cay fun i => u i+v i-1) a.1 b.1 c.1 := by
    unfold q; rw [avAB]; simp [diag,cay]
  unfold lines
  simp only [he,const]

theorem align {u v : G → ℝ} (h : Separate u v) :
    T (cay fun i => u i + v i - 1) =
      av fun x => av fun y => hit (mix (lines (cay u) x) (lines (cay v) y)) := by
  calc
    _ = T (diag u v) := t_diag u v
    _ = T (half u v) := by
      rw [swap, swap (half u v)]
      unfold T lines; rw [d_half h]
    _ = T (sep u v) := by unfold T lines; rw [half_sep h]
    _ = _ := by
      unfold T val
      rw [pair_av]
      have he (a b c : quad G) : q (sep u v) a b c =
          q (cay u) a.1 b.1 c.1 + q (cay v) a.2 b.2 c.2 - 1 := by
        unfold q; rw [avAB]; exact joint h ..
      unfold lines mix; simp only [he]

#print axioms align
end G12.Chrom

