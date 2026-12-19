import GaloisForLFunctions.HTGeometry.Distinctions.SymmetryCanMoveAnItemToAComposite

/-!
# The complete criterion for a dynamics of individual items

All minimum joint records name unique permutations precisely when singleton profiles separate items and their subset of states is preserved by the intrinsic group. Both tests are computed from the original bit alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

open Incomplete

/-- Even the identity record detects failure of point separation. -/
theorem expresses_identity [Finite X] :
    (∃! p : Equiv.Perm X, Keeps M p ∧ record M id = record M p) ↔ Separate M := by
  have k : Keeps M id := by intro S;rw [Set.image_id]
  refine ⟨fun l x y b => ?_,fun s => (simple_record s).mp (record_minimum k)⟩
  let e := Equiv.swap x y
  have t (z) : point M (e z) = point M z := by
    unfold e
    by_cases h : z = x
    · subst z
      rw [Equiv.swap_apply_left]
      exact b.symm
    by_cases a : z = y
    · subst z
      rw [Equiv.swap_apply_right]
      exact b
    rw [Equiv.swap_apply_of_ne_of_ne h a]
  have q : Keeps M e := by
    intro S
    apply same_mark
    have a : profile M '' ((fun z => ({e z} : Set X)) '' S) =
        profile M '' ((fun z => ({z} : Set X)) '' S) := by
      simp only [Set.image_image]
      exact congrArg (fun f => f '' S) (funext t)
    have w := (finite_complete M).stable a
    rwa [show ⋃₀ ((fun z => ({e z} : Set X)) '' S) = e '' S from out_ordinary e S,atoms] at w
  have a : e = Equiv.refl X := l.unique ⟨q,(same_record k q).mpr (fun z => (t z).symm)⟩ ⟨k,rfl⟩
  exact (congrArg (fun v : Equiv.Perm X => v x) a.symm).trans (Equiv.swap_apply_left _ _)

theorem point_lifting [Finite X] (M : Set (Set X)) :
    (∀ B : Set (Set (Bool × X)), MinimumPoints M B →
      ∃! p : Equiv.Perm X, Keeps M p ∧ B = record M p) ↔ Separate M := by
  have k : Keeps M id := by intro S;rw [Set.image_id]
  exact ⟨fun h => expresses_identity.mp (h _ (record_minimum k)),
    fun s _ => (simple_record s).mp⟩

theorem point_preservation [Finite X] (M : Set (Set X)) :
    (∀ B : Set (Set (Bool × X)), Minimum M B → MinimumPoints M B) ↔
      ∀ e, Symmetry M e → MarksPoints (finite_complete M) e := by
  constructor
  · intro h e t
    let g := finite_complete M
    have a := t.on_two.anchored (i := false) g rfl
    exact ((a.named_iff (t.linked g).1).mp (h _ (link_minimum g t))) true
  intro p B b
  have t := (minimum_iff false).mp b
  obtain ⟨E,l,_⟩ := t.coordinates (finite_complete M) false
  exact (l.named_iff t).mpr (fun j => p _ (l.1 j))

/-- No assumption about separation or closure of singletons. This tests
precisely when every minimal joint experiment has a unique item permutation. -/
theorem item_criterion [Finite X] (M : Set (Set X)) :
    (∀ B : Set (Set (Bool × X)), Minimum M B →
       ∃! p : Equiv.Perm X, Keeps M p ∧ B = record M p) ↔
     Separate M ∧ ∀ e, Symmetry M e → MarksPoints (finite_complete M) e := by
  constructor
  · intro t
    refine ⟨(point_lifting M).mp (fun B h => t B (h.minimum false)),
      (point_preservation M).mp (fun B h => ?_)⟩
    obtain ⟨p,⟨l,rfl⟩,_⟩ := t B h
    exact record_minimum l
  rintro ⟨s,t⟩ B h
  exact (simple_record s).mp ((point_preservation M).mpr t B h)

/-- The extension, square and point tests for an arbitrary finite experiment. -/
theorem observed_system (n : ℕ) (M : Set (Set (Fin n))) :
    (∀ B C : Set (Set (Bool × Fin n)),
      (∃! K, Extension M B C K) ↔ Minimum M B ∧ Minimum M C) ∧
    (∀ B C : Set (Set (Bool × Fin n)),
      Compatible M B C ↔ ∃! P, Square M B C P) ∧
    (∀ B C : Set (Set (Bool × Fin n)),
      Compatible M B C ↔ ∃ D, Then M B C D ∧ Then M C B D) ∧
    ((∀ B : Set (Set (Bool × Fin n)), Minimum M B →
      ∃! p : Equiv.Perm (Fin n), Keeps M p ∧ B = record M p) ↔
      Separate M ∧ ∀ e, Symmetry M e → MarksPoints (finite_complete M) e) :=
  ⟨fun _ _ => (unique_extension _ _ _).symm,unique_square M,common_result M,item_criterion M⟩

#print axioms expresses_identity
#print axioms point_lifting
#print axioms point_preservation
#print axioms item_criterion
#print axioms observed_system

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
