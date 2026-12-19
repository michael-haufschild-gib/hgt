import GaloisForLFunctions.HTGeometry.Distinctions.RestoredItems

/-!
# Reconstruction of every nonconstant unary reading

Each isomorphism of the tables extends uniquely to the
statement logic. That extension carries every selected
nonconstant reading and its entire loss, in particular its
canonical reversal. The two constant tests leave no trace.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

theorem Extends.read (t : Extends e f) (u : Loss B) :
    e '' yes u = yes (liftOrder f u) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image,yes_iff,yes_iff,← t,(lifted f).may,← f.map_top,
    f.injective.eq_iff]

def Selected (f : B ≃o C) (S : Set (Loss B)) (F : Set (Loss C)) :=
  ∀ u, u ≠ ⊥ → u ≠ forget ⊤ → (liftOrder f u ∈ F ↔ u ∈ S)

theorem lift_top (f : B ≃o C) : liftOrder f (forget ⊤) = forget ⊤ := by
  rw [lifted f,f.map_top]

theorem Extends.selected (a : Ample B) (t : Extends e f)
    (k : Blocks.Carries e (table S) (table F)) : Selected f S F := by
  intro u n m
  have b := inhabited.mp ((inhabited.mpr a).map e)
  have j := k (yes u)
  rwa [t.read,visible b,visible a,← (liftOrder f).map_bot,← lift_top f,Ne,Ne,
    (liftOrder f).injective.eq_iff,(liftOrder f).injective.eq_iff,
    and_iff_left (And.intro n m),and_iff_left (And.intro n m)] at j

theorem report (h : Ample B) (t : Extends e f) (k : Selected f S F) (u : Loss B) :
    e '' yes u ∈ table F ↔ yes u ∈ table S := by
  have r := inhabited.mp ((inhabited.mpr h).map e)
  rw [t.read,visible r,visible h,← (liftOrder f).map_bot,← lift_top f,
    Ne,Ne,(liftOrder f).injective.eq_iff,(liftOrder f).injective.eq_iff]
  exact ⟨fun p => ⟨(k _ p.2.1 p.2.2).mp p.1,p.2⟩,fun p =>
    ⟨(k _ p.2.1 p.2.2).mpr p.1,p.2⟩⟩

theorem Extends.carries (h : Ample B) (t : Extends e f) (k : Selected f S F) :
    Blocks.Carries e (table S) (table F) := by
  intro D
  constructor
  · intro p
    obtain ⟨v,_,l⟩ := p.1
    obtain ⟨u,rfl⟩ := (liftOrder f).surjective v
    rw [← t.read] at l
    rw [← e.injective.image_injective l]
    exact (report h t k u).mp (l.symm ▸ p)
  intro p
  obtain ⟨u,_,rfl⟩ := p.1
  exact (report h t k u).mpr p

theorem reconstruction (h : Ample B) (a : Faithful S) (b : Faithful F) :
    Blocks.Carries e (table S) (table F) ↔ ∃! f : B ≃o C, Extends e f ∧ Selected f S F := by
  constructor
  · intro p
    obtain ⟨f,t,u⟩ := existence h a b p
    exact ⟨f,⟨t,t.selected h p⟩,fun _ m => u _ m.1⟩
  rintro ⟨f,⟨t,k⟩,_⟩
  exact t.carries h k

theorem restoration (h : Ample B) (a : Answers.regional S) (b : Answers.regional F) :
    Blocks.Carries e (table S) (table F) ↔
      ∃! f : B ≃o C, Extends e f ∧ ∀ u, liftOrder f u ∈ F ↔ u ∈ S := by
  rw [reconstruction h (regional a) (regional b)]
  constructor
  · rintro ⟨f,⟨t,k⟩,_⟩
    refine ⟨f,⟨t,fun u => ?_⟩,fun _ v => unique h v.1 t⟩
    by_cases n : u = ⊥
    · rw [n,(liftOrder f).map_bot]
      exact iff_of_true (Blocks.has_identity b) (Blocks.has_identity a)
    by_cases m : u = forget ⊤
    · rw [m,lift_top]
      exact iff_of_true (b _) (a _)
    exact k u n m
  rintro ⟨f,⟨t,k⟩,_⟩
  exact ⟨f,⟨t,fun u _ _ => k u⟩,fun _ v => unique h v.1 t⟩

#print axioms Extends.read
#print axioms Extends.selected
#print axioms Extends.carries
#print axioms reconstruction
#print axioms restoration

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
