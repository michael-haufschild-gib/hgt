import GaloisForLFunctions.HTGeometry.Distinctions.AnswersOnSets

/-!
# Which families recover all the target images?

For each input one reading must identify the target
at that input. The reading can depend on the input. An
explicit failure is the outside of a target class before
and after adding just one member of the class.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

def Fixes (f : X → Y) (g : X → Z) (x : X) :=
  ∀ y, f x = f y → g x = g y

def Local (F : ∀ i, X → V i) (g : X → Z) := ∀ x, ∃ i, Fixes (F i) g x

def images (F : ∀ i, X → V i) (i : I) := reportSet (F i)

theorem add_item :
    reportSet f (insert x A) = reportSet f A ↔ f x ∈ reportSet f A := by
  constructor
  · intro l
    rw [← l]
    exact ⟨x,.inl rfl,rfl⟩
  intro k
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl|a,rfl⟩
    · exact k
    exact ⟨z,a,rfl⟩
  exact fun _ ⟨z,a,l⟩ => ⟨z,.inr a,l⟩

theorem witness :
    reportSet f (insert x {z | g x ≠ g z}) = reportSet f {z | g x ≠ g z} ↔
      ¬Fixes f g x := by
  rw [add_item]
  exact ⟨fun ⟨_,p,t⟩ h => p (h _ t.symm),fun h => by_contra fun b =>
    h fun y e => by_contra fun n => b ⟨y,n,e.symm⟩⟩

theorem Local.includes (r : Local F g)
    (m : ∀ i, reportSet (F i) A ⊆ reportSet (F i) D) :
    reportSet g A ⊆ reportSet g D := by
  rintro _ ⟨x,t,rfl⟩
  obtain ⟨i,k⟩ := r x
  obtain ⟨y,l,e⟩ := m i ⟨x,t,rfl⟩
  exact ⟨y,l,(k y e.symm).symm⟩

theorem on_sets :
    ObservationFamilyRecovers (images F) (reportSet g) ↔ Local F g := by
  constructor
  · intro r x
    by_contra b
    have l := r (insert x {z | g x ≠ g z}) {z | g x ≠ g z}
      (fun i => witness.mpr fun m => b ⟨i,m⟩)
    exact witness.mp l fun _ e => e
  exact fun h _ _ t => Set.Subset.antisymm (h.includes fun i => (t i).le)
    (h.includes fun i => (t i).ge)

theorem Local.recovers (r : Local F g) : ObservationFamilyRecovers F g := by
  intro x y e
  obtain ⟨i,k⟩ := r x
  exact k y (e i)

theorem local_factor :
    FactorsThroughRange (observationRecord (images F)) (reportSet g) ↔ Local F g := by
  rw [← observationFamilyRecovers_iff_factorsThroughRecordRange,on_sets]

#print axioms add_item
#print axioms witness
#print axioms Local.includes
#print axioms on_sets
#print axioms Local.recovers
#print axioms local_factor

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
