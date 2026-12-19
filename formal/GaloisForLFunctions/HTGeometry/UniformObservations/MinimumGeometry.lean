import GaloisForLFunctions.HTGeometry.UniformObservations.Twist

/-!
# What must be checked at a minimum extension

At minimum size every vertex is observed or forced. The claw test
only needs to be applied with its centre at an observed vertex. Even
there, it suffices to compare newly added points sharing a forcing arm.
When the shorter side has at most two points all these tests follow.
When both sides have at least three, a transposition breaks the law
without changing the size, observed exclusions or reversibility.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Cross

open LocalTests

variable {a b : ℕ} {F : Type*} {M : Set (Set F)} {f : Points a b → F}

/-- All points forced by the same original alternative on one arm
exclude each other. -/
def ArmTest (M : Set (Set F)) (f : Points a b → F) : Prop :=
  ∀ ⦃i j k l z w⦄, New M f i j z → New M f k l w → i = k ∨ j = l → Touch M z w

def AtObserved (M : Set (Set F)) (f : Points a b → F) : Prop :=
  ∀ o ⦃x y z⦄, Touch M (f o) x → Touch M (f o) y → Touch M (f o) z →
    Touch M x y ∨ Touch M y z ∨ Touch M x z

private theorem cover_two {p q : F → Prop}
    (pc : ∀ ⦃x y⦄, p x → p y → Touch M x y)
    (qc : ∀ ⦃x y⦄, q x → q y → Touch M x y)
    {x y z : F} (u : p x ∨ q x) (v : p y ∨ q y) (w : p z ∨ q z) :
    Touch M x y ∨ Touch M y z ∨ Touch M x z := by
  rcases u with u|u <;> rcases v with v|v
  · exact .inl (pc u v)
  · exact .inr (w.elim (fun h => .inr (pc u h)) (fun h => .inl (qc v h)))
  · exact .inr (w.elim (fun h => .inl (pc v h)) (fun h => .inr (qc u h)))
  · exact .inl (qc u v)

variable (h : Faithful (wedge a b) M f) (d : NoDiamond M)

include h d

theorem arms_of_observed (t : AtObserved M f) : ArmTest M f := by
  intro i j k l z w u v e
  have p (o) (oz : Touch M (f o) z) (ow : Touch M (f o) w) : Touch M z w :=
    (t o oz ow ((h.2 _ _).mp (central _).flip)).resolve_right
      (fun g => g.elim (new_avoids h d v) (new_avoids h d u))
  rcases e with rfl|rfl
  · exact p _ u.2.1 v.2.1
  exact p _ u.2.2.flip v.2.2.flip

variable [Fintype F] (sq : Squares M) (size : Fintype.card F = (a+1)*(b+1))

include sq size

theorem cases_minimum (z : F) :
    z = f centre ∨ (∃ i, z = f (west i)) ∨ (∃ j, z = f (east j)) ∨
      ∃ i j, New M f i j z := by
  by_cases p : z ∈ Set.range f
  · obtain ⟨x,rfl⟩ := p
    rcases x with (_|j)
    · rename_i x
      cases x with
      | none => exact .inl rfl
      | some i => exact .inr (.inl ⟨i,rfl⟩)
    · exact .inr (.inr (.inl ⟨j,rfl⟩))
  exact .inr (.inr (.inr (((equality h d sq size).2 _).mp p)))

theorem connected_minimum : Connected M := by
  have go (x) : Joined M (f centre) x := by
    by_cases p : x ∈ Set.range f
    · obtain ⟨u,rfl⟩ := p
      exact Relation.ReflTransGen.single ((h.2 _ _).mp (central _))
    obtain ⟨i,j,u⟩ := ((equality h d sq size).2 _).mp p
    exact (Relation.ReflTransGen.single ((h.2 _ _).mp (central _))).tail u.2.1
  exact fun x y => (joined_reverse (go x)).trans (go y)

private theorem near_arms (t : ArmTest M f) {i j z w} (u : New M f i j z)
    (zw : Touch M z w) : Touch M (f (west i)) w ∨ Touch M (f (east j)) w := by
  rcases cases_minimum h d sq size w with rfl|⟨k,rfl⟩|⟨l,rfl⟩|⟨k,l,v⟩
  · exact .inl ((h.2 _ _).mp (central _).flip)
  · exact .inl ((h.2 _ _).mp ((touch_wedge _ _).mpr True.intro))
  · exact .inr ((h.2 _ _).mp ((touch_wedge _ _).mpr True.intro))
  by_cases n : Touch M z (f (east l))
  · have e := (new_determines h d u (show New M f i l z from ⟨u.1,u.2.1,n⟩)).2
    exact .inr (e.symm ▸ v.2.2.flip)
  obtain ⟨q,p⟩ := exists_new h sq i l
  have e := d n (t u p (.inl rfl)) p.2.2 zw v.2.2 (t p v (.inr rfl))
  exact .inl (e ▸ p.2.1)

theorem noClaw_of_arms (t : ArmTest M f) : NoClaw M := by
  have prim : AtObserved M f := by
    intro o x y z ox oy oz
    let p (w : F) := Touch M (f centre) w ∧ Touch M (f o) w
    let q (w : F) := ¬ Touch M w (f centre) ∧ Touch M (f o) w
    have split (w) (u : Touch M (f o) w) : p w ∨ q w := by
      by_cases g : Touch M w (f centre)
      · exact .inl ⟨g.flip,u⟩
      exact .inr ⟨g,u⟩
    by_cases e : o = centre
    · subst o
      have src (w) (u : Touch M (f centre) w) : ∃ r, w = f r := by
        by_cases g : w ∈ Set.range f
        · obtain ⟨r,rfl⟩ := g
          exact ⟨r,rfl⟩
        obtain ⟨i,j,b⟩ := ((equality h d sq size).2 _).mp g
        exact (new_avoids h d b u.flip).elim
      obtain ⟨r,rfl⟩ := src _ ox
      obtain ⟨s,rfl⟩ := src _ oy
      obtain ⟨u,rfl⟩ := src _ oz
      rw [← h.2,← h.2,← h.2]
      have k : NoClaw (wedge a b) := by rw [wedge_eq]; exact (sides _ _).noClaw
      exact k (central _) (central _) (central _)
    let edge : Link M := ⟨f centre,f o,fun eq => e (h.1 eq.symm),(h.2 _ _).mp (central _)⟩
    have pc : ∀ ⦃u v⦄, p u → p v → Touch M u v :=
      fun _ _ a b => edge.clique d a b
    have qc : ∀ ⦃u v⦄, q u → q v → Touch M u v := by
      have outer {w} (a : q w) : ∃ i j, New M f i j w :=
        ((equality h d sq size).2 _).mp
          (by rintro ⟨r,rfl⟩; exact a.1 ((h.2 _ _).mp (central _).flip))
      intro u v r s
      obtain ⟨i,j,hu⟩ := outer r
      obtain ⟨k,l,hv⟩ := outer s
      rcases o with (w|w)
      · cases w with
        | none => exact (e rfl).elim
        | some w =>
          exact t (show New M f w j u from ⟨hu.1,r.2,hu.2.2⟩)
            (show New M f w l v from ⟨hv.1,s.2,hv.2.2⟩) (.inl rfl)
      · exact t (show New M f i w u from ⟨hu.1,hu.2.1,r.2.flip⟩)
          (show New M f k w v from ⟨hv.1,hv.2.1,s.2.flip⟩) (.inr rfl)
    exact cover_two pc qc (split _ ox) (split _ oy) (split _ oz)
  intro o x y z ox oy oz
  by_cases g : o ∈ Set.range f
  · obtain ⟨u,rfl⟩ := g
    exact prim u ox oy oz
  obtain ⟨i,j,u⟩ := ((equality h d sq size).2 _).mp g
  let l : Link M := ⟨o,f (west i),new_outside h d u _,u.2.1.flip⟩
  let r : Link M := ⟨o,f (east j),new_outside h d u _,u.2.2⟩
  have split {w} (v : Touch M o w) : w ∈ l.line ∨ w ∈ r.line :=
    (near_arms h d sq size t u v).elim (fun a => .inl ⟨v,a⟩) (fun a => .inr ⟨v,a⟩)
  exact cover_two (p := fun z => z ∈ l.line) (q := fun z => z ∈ r.line)
    (fun _ _ => l.clique d) (fun _ _ => r.clique d) (split ox) (split oy) (split oz)

theorem enough_at_observed :
    (∃ m, Binary.Responds M m) ↔ AtObserved M f := by
  rw [Binary.exists_iff]
  exact ⟨fun p o => p.2.1 (o := f o), fun p =>
    ⟨connected_minimum h d sq size,noClaw_of_arms h d sq size (arms_of_observed h d p),d,sq⟩⟩

theorem enough_on_arms :
    (∃ m, Binary.Responds M m) ↔ ArmTest M f := by
  rw [enough_at_observed h d sq size]
  exact ⟨arms_of_observed h d,fun t o => noClaw_of_arms h d sq size t (o := f o)⟩

#print axioms connected_minimum
#print axioms enough_at_observed
#print axioms enough_on_arms

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Cross
