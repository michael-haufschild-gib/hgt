import GaloisForLFunctions.HTGeometry.Distinctions.SimultaneousResets

/-!
# An observation that splits distributes over arbitrary meets

A single admissible choice forces joining its kernel to commute
with all common refinements, even infinite ones. This is an
order obstruction to the existence of any such representative.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

theorem Lift.read (p : Lift H K f) (s : L ∈ closure H) :
    (K ⊔ L) x y ↔ L (f x) (f y) := by
  rw [← p.2,← p.1.trace s,Setoid.comap_rel]

theorem Splits.distributes (h : Splits H K) (s : S ⊆ closure H) :
    K ⊔ sInf S = sInf ((fun L => K ⊔ L) '' S) := by
  obtain ⟨f,p⟩ := h
  have r : Lift H K f := p
  apply Setoid.ext
  intro x y
  rw [r.read (closed_meets s),Setoid.sInf_iff,Setoid.sInf_iff]
  constructor
  · rintro a _ ⟨L,l,rfl⟩
    exact (r.read (s l)).mpr (a _ l)
  intro a L l
  exact (r.read (s l)).mp (a _ ⟨_,l,rfl⟩)

theorem Splits.binary (h : Splits H K) (s : L ∈ closure H) (t : J ∈ closure H) :
    K ⊔ (L ⊓ J) = (K ⊔ L) ⊓ (K ⊔ J) := by
  have a : L ⊓ J ∈ closure H := fun _ p _ _ q => ⟨s _ p q.1,t _ p q.2⟩
  obtain ⟨f,p⟩ := h
  have r : Lift H K f := p
  apply Setoid.ext
  intro x y
  change (K ⊔ (L ⊓ J)) x y ↔ (K ⊔ L) x y ∧ (K ⊔ J) x y
  rw [r.read a,r.read s,r.read t]
  exact Iff.rfl

#print axioms Lift.read
#print axioms Splits.distributes
#print axioms Splits.binary

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
