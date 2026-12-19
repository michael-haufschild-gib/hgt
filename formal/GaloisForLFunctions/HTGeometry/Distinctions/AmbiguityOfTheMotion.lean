import GaloisForLFunctions.HTGeometry.Distinctions.FixedByEveryMotion

/-!
# Which choices of truth give identical reversals?

As soon as any nontrivial answer class exists, the
fixed items of all reversals distinguish the possible
logics. Otherwise every reversal is the identity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

variable {x y z : X}

open Loss

variable {R T : Setoid X}

def SameMoves (A : Set (Setoid X)) (L M : BooleanAlgebra X) :=
  ∀ R ∈ A, ∀ x y, Motion L R x y ↔ Motion M R x y

def SameFixed (A : Set (Setoid X)) (L M : BooleanAlgebra X) :=
  ∀ x, Still A L x ↔ Still A M x

theorem motion_without_blocks (k : Interprets A L) (n : ¬ (ungroup A).Nonempty)
    (r : R ∈ A) : Motion L R x y ↔ x = y := by
  letI := L
  obtain ⟨S,t,rfl⟩ := legal_iff.mp k
  have p := trivial_iff.mpr (mt (Blocks.nonempty (from_regional t)).mpr n)
  obtain rfl := (one_test p t).mp r
  rw [motion]
  exact Eq.to_iff (congrArg (· = y)
    (stationary.mpr (show (⊥ : Loss X).Keeps x from rfl)))

theorem fixed_determine (l : Interprets A L) (m : Interprets A M)
    (b : (ungroup A).Nonempty) (f : SameFixed A L M) : L = M := by
  apply l.unique m
  rw [still_truth m b,← f,← still_truth l b]

theorem same_moves (l : Interprets A L) (m : Interprets A M) :
    SameMoves A L M ↔ L = M ∨ ¬ (ungroup A).Nonempty := by
  refine ⟨fun h => or_iff_not_imp_right.mpr fun b => fixed_determine l m (not_not.mp b)
    (fun x => ⟨fun t R r => (h R r x x).mp (t _ r),
      fun t R r => (h R r x x).mpr (t _ r)⟩),?_⟩
  rintro (rfl|n) R r x y
  · exact Iff.rfl
  rw [motion_without_blocks l n r,motion_without_blocks m n r]

theorem fixed_iff_moves (l : Interprets A L) (m : Interprets A M) :
    SameFixed A L M ↔ SameMoves A L M := by
  refine ⟨fun h => (same_moves l m).mpr (or_iff_not_imp_right.mpr fun b =>
    fixed_determine l m (not_not.mp b) h),fun h x =>
    ⟨fun t R r => (h R r x x).mp (t _ r),fun t R r => (h R r x x).mpr (t _ r)⟩⟩

#print axioms motion_without_blocks
#print axioms fixed_determine
#print axioms same_moves
#print axioms fixed_iff_moves

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
