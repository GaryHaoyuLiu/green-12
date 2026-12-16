import Std
/- Green's open problem 12 (Oxford list, p. 9): exact finite models.
   The central equivalence is valid for *any* Boolean binary relation, without density,
   symmetry, group, or nondegeneracy hypotheses. Distinct coordinates are NOT required. -/
namespace Green
variable {α β : Type}

def cross (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

@[simp] theorem mem_cross (xs : List α) (ys : List β) (x : α) (y : β) :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross]

theorem nd_cross {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  induction xs with
  | nil => simp [cross]
  | cons x tail ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    change ((ys.map fun y => (x,y)) ++ cross tail ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h he => h (congrArg Prod.snd he)) hy, ih ht, ?_⟩
    intro a ha b hb he
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    subst b
    exact hn ((mem_cross tail ys x y).mp hb).1

abbrev Five (α : Type) := α × α × α × α × α

def five (xs : List α) : List (Five α) := cross xs (cross xs (cross xs (cross xs xs)))

theorem nd_five {xs : List α} (hx : xs.Nodup) : (five xs).Nodup :=
  nd_cross hx (nd_cross hx (nd_cross hx (nd_cross hx hx)))

abbrev Tuple (α : Type) := Five α × Five α
abbrev Walk (α : Type) := Five (α × α)

def pair : Tuple α → Walk α
  | ((x0,x1,x2,x3,x4),(y0,y1,y2,y3,y4)) =>
    ((x0,y1),(x1,y2),(x2,y3),(x3,y4),(x4,y0))

def unpair : Walk α → Tuple α
  | ((x0,y1),(x1,y2),(x2,y3),(x3,y4),(x4,y0)) =>
    ((x0,x1,x2,x3,x4),(y0,y1,y2,y3,y4))

@[simp] theorem unpair_pair (t : Tuple α) : unpair (pair t) = t := rfl
@[simp] theorem pair_unpair (w : Walk α) : pair (unpair w) = w := rfl

variable (R : α → α → Bool)

def valid : Tuple α → Bool
  | ((a,b,c,d,e),(p,q,r,s,t)) =>
    R a p && R a q && R a r &&
    R b q && R b r && R b s &&
    R c r && R c s && R c t &&
    R d s && R d t && R d p &&
    R e t && R e p && R e q

def rung (p : α × α) : Bool := R p.1 p.2
def edge (p q : α × α) : Bool := R p.1 q.2 && R q.1 p.2

def closed : Walk α → Bool
  | (a,b,c,d,e) => edge R a b && edge R b c && edge R c d && edge R d e && edge R e a

def tuples (G : List α) := (cross (five G) (five G)).filter (valid R)

def walks (G : List α) := (five ((cross G G).filter (rung R))).filter (closed R)

set_option maxHeartbeats 1000000 in
theorem mem_equiv (G : List α) (t : Tuple α) :
    pair t ∈ walks R G ↔ t ∈ tuples R G := by
  obtain ⟨⟨a,b,c,d,e⟩,⟨p,q,r,s,u⟩⟩ := t
  simp only [pair, walks, tuples, five, List.mem_filter, mem_cross,
             valid, closed, edge, rung, Bool.and_eq_true]
  simp only [and_assoc, and_left_comm, and_comm]

theorem count_one [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) (ha : a ∈ l) :
    l.count a = 1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases he : x = a
    · subst x
      rw [List.count_cons_self, List.count_eq_zero.mpr hn]
    · rw [List.count_cons_of_ne he]
      exact ih ht ((List.mem_cons.mp ha).resolve_left (Ne.symm he))

theorem perm_ext [DecidableEq α] {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases ha : a ∈ xs
  · rw [count_one hx a ha, count_one hy a ((h a).mp ha)]
  · rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr (mt (h a).mpr ha)]

theorem nd_tuples {G : List α} (hg : G.Nodup) : (tuples R G).Nodup :=
  List.Pairwise.filter _ (nd_cross (nd_five hg) (nd_five hg))

theorem nd_walks {G : List α} (hg : G.Nodup) : (walks R G).Nodup :=
  List.Pairwise.filter _ (nd_five (List.Pairwise.filter _ (nd_cross hg hg)))

theorem pair_perm [DecidableEq α] {G : List α} (hg : G.Nodup) :
    ((tuples R G).map pair).Perm (walks R G) := by
  refine perm_ext (List.Pairwise.map _ (fun _ _ ne h => ne (congrArg unpair h))
    (nd_tuples R hg)) (nd_walks R hg) ?_
  intro w
  constructor
  · intro hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact (mem_equiv R G t).mpr ht
  · intro hw
    exact List.mem_map.mpr ⟨unpair w, (mem_equiv R G (unpair w)).mp hw, rfl⟩

theorem count_equiv [DecidableEq α] {G : List α} (hg : G.Nodup) :
    (tuples R G).length = (walks R G).length := by
  simpa using (pair_perm R hg).length_eq

def cyclic (n : Nat) (A : List Nat) (x y : Nat) := A.contains ((x + y) % n)

def literalL (n : Nat) (A : List Nat) := (tuples (cyclic n A) (List.range n)).length
def walkL (n : Nat) (A : List Nat) := (walks (cyclic n A) (List.range n)).length

theorem cyclic_equiv (n : Nat) (A : List Nat) : literalL n A = walkL n A :=
  count_equiv _ List.nodup_range

def accepted (n : Nat) (A : List Nat) : Bool :=
  decide (0 < n) && decide A.Nodup && A.all (fun x => decide (x < n)) &&
  decide (n^5 * walkL n A < A.length^15)

theorem accepted_iff (n : Nat) (A : List Nat) :
    accepted n A = true ↔
    0 < n ∧ A.Nodup ∧ (∀ x ∈ A, x < n) ∧ n^5 * literalL n A < A.length^15 := by
  simp [accepted, cyclic_equiv, and_assoc]

#print axioms count_equiv
#print axioms accepted_iff
end Green
