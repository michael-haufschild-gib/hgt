import GaloisForLFunctions.HTGeometry.Distinctions.LocalOrientations

/-!
# An obstruction to a common choice of labels

If two places are seen with a central place, but never together,
one cannot connect them through places never seen with the centre.
Such a connection would force equal answers, while views containing
the centre could consistently require opposite answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {x y a b j : I} {W U : Set I}

def ConstantAlong (H : Set (Set I)) (W S : Set I) :=
  ∀ i ∈ W, ∀ j ∈ W, together H i j → (i ∈ S ↔ j ∈ S)

def Linked (H : Set (Set I)) (W : Set I) (i j : I) :=
  ∀ S, ConstantAlong H W S → (i ∈ S ↔ j ∈ S)

def fringe (H : Set (Set I)) (W : Set I) (y : I) :=
  {z | z ∈ W ∧ Linked H W y z}

theorem together.swap (p : together H i j) : together H j i := by
  obtain ⟨D,d,m,n⟩ := p
  exact ⟨D,d,n,m⟩

theorem fringe_in (p : y ∈ W) : y ∈ fringe H W y :=
  ⟨p,fun _ _ => Iff.rfl⟩

theorem fringe_next (p : i ∈ fringe H W y) (q : j ∈ W) (h : together H i j) :
    j ∈ fringe H W y :=
  ⟨q,fun _ k => (p.2 _ k).trans (k _ p.1 _ q h)⟩

def splitAt (x b : I) (A : Set I) : Set I := if x ∈ A then {b} else ∅

theorem split_consistent (n : ¬together H a b) (f : ∀ i ∈ W, ¬together H x i) :
    ConsistentCuts H (insert x (insert a (insert b W))) (splitAt x b) := by
  have one (A : Set I) (h : A ∈ H) (p : x ∈ A) (q : b ∈ A) (i : I)
      (u : i ∈ insert x (insert a (insert b W))) (m : i ∈ A) (e : i ≠ x) : i = b := by
    rcases u with rfl|rfl|rfl|u
    · exact (e rfl).elim
    · exact (n ⟨A,h,m,q⟩).elim
    · rfl
    exact (f _ u ⟨A,h,p,m⟩).elim
  intro A h B k
  by_cases p : x ∈ A
  · by_cases q : x ∈ B
    · exact .inl fun _ _ _ _ => by simp only [splitAt,if_pos p,if_pos q]
    by_cases bA : b ∈ A
    · right
      intro i u m l
      have e := one _ h p bA i u m (fun e => q (e ▸ l))
      simp [splitAt,p,q,e]
    left
    intro i _ m _
    have e : i ≠ b := fun t => bA (t ▸ m)
    simp [splitAt,p,q,e]
  by_cases q : x ∈ B
  · by_cases bB : b ∈ B
    · right
      intro i u m l
      have e := one _ k q bB i u l (fun e => p (e ▸ m))
      simp [splitAt,p,q,e]
    left
    intro i _ _ l
    have e : i ≠ b := fun t => bB (t ▸ l)
    simp [splitAt,p,q,e]
  exact .inl fun _ _ _ _ => by simp only [splitAt,if_neg p,if_neg q]

theorem Orientable.closes (g : Orientable H) (l : together H x a) (m : together H x b)
    (f : ∀ i ∈ W, ¬together H x i) (s : i ∈ W) (t : j ∈ W) (e : Linked H W i j)
    (p : together H i a) (q : together H j b) : together H a b := by
  by_contra n
  obtain ⟨S,o⟩ := g _ _ (split_consistent n f)
  let U := insert x (insert a (insert b W))
  have xu : x ∈ U := Or.inl rfl
  have au : a ∈ U := Or.inr (Or.inl rfl)
  have bu : b ∈ U := Or.inr (Or.inr (Or.inl rfl))
  have wu : W ⊆ U := fun _ z => Or.inr (Or.inr (Or.inr z))
  have eq (u v : I) (d : u ∈ W) (r : v ∈ U) (h : together H u v) :
      u ∈ S ↔ v ∈ S := by
    obtain ⟨A,k,i',j'⟩ := h
    have a' : x ∉ A := fun x' => f _ d ⟨A,k,x',i'⟩
    apply (o A k _ (wu d) i' _ r j').mpr
    simp [splitAt,a']
  have c : ConstantAlong H W S := fun _ u _ v h => eq _ _ u (wu v) h
  have ab : a ∈ S ↔ b ∈ S := ((eq _ _ s au p).symm.trans (e S c)).trans (eq _ _ t bu q)
  have xb : x ≠ b := fun h => n (h ▸ l.swap)
  have d : a ≠ b := fun h => by
    obtain ⟨A,k,_,z⟩ := m
    exact n ⟨A,k,h.symm ▸ z,z⟩
  obtain ⟨A,h,u,v⟩ := l
  have xa : x ∈ S ↔ a ∈ S := (o _ h _ xu u _ au v).mpr (by simp [splitAt,u,xb,d])
  obtain ⟨B,k,r,w⟩ := m
  have z := (o _ k _ xu r _ bu w).mp (xa.trans ab)
  simp [splitAt,r,xb] at z

#print axioms fringe_next
#print axioms split_consistent
#print axioms Orientable.closes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
