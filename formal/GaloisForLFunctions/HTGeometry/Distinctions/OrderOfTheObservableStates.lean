import GaloisForLFunctions.HTGeometry.Distinctions.LawsDeterminedByTheRecord

/-!
# The observable ordered set and its colour

Under simultaneous replacement a sample has a largest equivalent representative. A change covering the profiles acts reversibly on this order, preserving its mark.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

/-- The closed samples, intrinsically ordered by inclusion. -/
abbrev Closed (M : Set (Set X)) := {S : Set X // hull M S = S}

def close (g : Complete M) (S : Set X) : Closed M := ⟨hull M S,g.closed S⟩

variable {g : Complete M} {e f : Equiv.Perm (Closed M)} {R W : Closed M}

theorem back (g : Complete M) (R : Closed M) : close g R.val = R :=
  Subtype.ext R.property

theorem close_equal (g : Complete M) :
    close g S = close g T ↔ profile M S = profile M T := by
  rw [g.represents]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem contained (g : Complete M) :
    close g S ≤ R ↔ S ⊆ R.val :=
  ⟨fun h => (holds _ _).trans h,fun t => (larger t).trans R.property.le⟩

theorem is_upper (g : Complete M) :
    close g (⋃₀ A) ≤ R ↔ ∀ S ∈ A, close g S ≤ R := by
  simp only [contained,Set.sUnion_subset_iff]

theorem absorbs (g : Complete M) :
    close g S ≤ close g T ↔ profile M (S ∪ T) = profile M T := by
  rw [contained,g.union_le]
  rfl

theorem colour (g : Complete M) (S : Set X) : (close g S).val ∈ M ↔ S ∈ M :=
  same_mark (g S)

/-- The intrinsic group preserves both inclusion and the mark. -/
def Symmetry (M : Set (Set X)) (e : Equiv.Perm (Closed M)) :=
  (∀ R W, e R ≤ e W ↔ R ≤ W) ∧ ∀ R, (e R).val ∈ M ↔ R.val ∈ M

def Induces (g : Complete M) (F : Set X → Set X) (e : Equiv.Perm (Closed M)) :=
  ∀ S, close g (F S) = e (close g S)

theorem Induces.unique (h : Induces g F e) (k : Induces g F f) : e = f := by
  apply Equiv.ext
  intro R
  rw [← back g R,← h,← k]

theorem Permitted.induced (h : Permitted M F) (c : Covers M F) (g : Complete M) :
    ∃ e, Induces g F e := by
  let r : Closed M → Closed M := fun R => close g (F R.val)
  have b (S : Set X) : r (close g S) = close g (F S) :=
    (close_equal g).mpr ((h.respects c).mpr (g S))
  have i : Function.Injective r := by
    intro R W l
    have j := (close_equal g).mpr (h.reflects ((close_equal g).mp l))
    rwa [back,back] at j
  have a : Function.Surjective r := by
    intro R
    obtain ⟨T,t⟩ := c R.val
    exact ⟨close g T,(b T).trans (((close_equal g).mpr t).trans (back g R))⟩
  exact ⟨Equiv.ofBijective _ ⟨i,a⟩,fun S => (b S).symm⟩

theorem Permitted.symmetry (h : Permitted M F) (c : Covers M F) (t : Induces g F e) :
    Symmetry M e := by
  constructor
  · intro R W
    rw [← back g R,← back g W,← t,← t,absorbs,absorbs,← h.binary c,h.respects c]
  intro R
  rw [← back g R,← t,colour,colour,h.single]

theorem Symmetry.inverse (h : Symmetry M e) : Symmetry M e.symm := by
  constructor
  · intro R W
    rw [← h.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  intro R
  rw [← h.2,Equiv.apply_symm_apply]

theorem Symmetry.then_do (h : Symmetry M e) (k : Symmetry M f) :
    Symmetry M (e.trans f) :=
  ⟨fun _ _ => (k.1 _ _).trans (h.1 _ _),fun _ => (k.2 _).trans (h.2 _)⟩

theorem identity_symmetry (M : Set (Set X)) :
    Symmetry M (Equiv.refl (Closed M)) := ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

#print axioms back
#print axioms close_equal
#print axioms contained
#print axioms is_upper
#print axioms absorbs
#print axioms colour
#print axioms Induces.unique
#print axioms Permitted.induced
#print axioms Permitted.symmetry
#print axioms Symmetry.inverse
#print axioms Symmetry.then_do
#print axioms identity_symmetry

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
