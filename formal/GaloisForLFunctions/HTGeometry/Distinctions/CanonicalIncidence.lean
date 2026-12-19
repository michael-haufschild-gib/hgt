import GaloisForLFunctions.HTGeometry.Distinctions.AllCompatibilityPatterns

/-!
# All unary changes and all first questions

One set supplies both sides of the incidence. A change acts
on an unnamed question either by keeping it or by losing it.
The incidence determines two closure operations and a canonical
family of compatible selections. Indexing by arbitrary labels
amounts exactly to taking the inverse image of this family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}

def reads (f : X → X) (p : Bit X) :=
  Bit.restrict f p = 0 ∨ Bit.restrict f p = p

def tests (M : Set (X → X)) := {p | ∀ f ∈ M, reads f p}

def maps (B : Set (Bit X)) := {f | ∀ p ∈ B, reads f p}

def Separates (B : Set (Bit X)) := ∀ x y, (∀ p ∈ B, p.obs x y) → x = y

def complex (X : Type*) := {M : Set (X → X) | Separates (tests M)}

theorem incidence : M ⊆ maps B ↔ B ⊆ tests M :=
  ⟨fun t _ p _ f => t f _ p,fun t _ f _ p => t p _ f⟩

theorem test_anti (l : M ⊆ N) : tests N ⊆ tests M := fun _ t _ m => t _ (l m)

theorem map_anti (l : B ⊆ C) : maps C ⊆ maps B := fun _ t _ b => t _ (l b)

theorem contains (M : Set (X → X)) : M ⊆ maps (tests M) := incidence.mpr Set.Subset.rfl

theorem embeds (B : Set (Bit X)) : B ⊆ tests (maps B) := incidence.mp Set.Subset.rfl

theorem close_tests (M : Set (X → X)) : tests (maps (tests M)) = tests M :=
  Set.Subset.antisymm (test_anti (contains M)) (embeds _)

theorem close_maps (B : Set (Bit X)) : maps (tests (maps B)) = maps B :=
  Set.Subset.antisymm (map_anti (embeds B)) (contains _)

theorem Separates.mono (h : Separates B) (l : B ⊆ C) : Separates C :=
  fun x y t => h x y fun _ p => t _ (l p)

theorem Separates.face (h : Separates B) : maps B ∈ complex X := h.mono (embeds B)

theorem down (h : M ∈ complex X) (l : N ⊆ M) : N ∈ complex X :=
  Separates.mono h (test_anti l)

theorem face_iff : M ∈ complex X ↔ ∃ B, Separates B ∧ M ⊆ maps B :=
  ⟨fun t => ⟨_,t,contains _⟩,fun ⟨_,h,l⟩ => down h.face l⟩

theorem cut_test {P : Set X} : Bit.cut P ∈ tests (F '' A) ↔ P ∈ questions F A := by
  constructor
  · exact fun t i a => by_order.mpr (t _ ⟨i,a,rfl⟩)
  rintro t _ ⟨i,a,rfl⟩
  exact by_order.mp (t _ a)

theorem pullback : Observable F A ↔ F '' A ∈ complex X := by
  rw [observable_iff]
  constructor
  · exact fun h x y u => h x y fun _ p => (asks _ _ _).mp (u _ (cut_test.mpr p))
  intro t x y u
  apply t
  intro p m
  obtain ⟨P,rfl⟩ := p.covers
  exact (asks _ _ _).mpr (u _ (cut_test.mp m))

theorem canonical : M ∈ complex X ↔ Observable id M := by
  rw [pullback,Set.image_id]

theorem finitary (X : Type*) : Finitary (complex X) := by
  have e : complex X = spectrum (id : (X → X) → X → X) := Set.ext fun _ => canonical
  rw [e]
  exact spectral id

theorem closure (M : Set (X → X)) : maps (tests M) = acts id M := by
  ext f
  have l (P : Set X) : Bit.cut P ∈ tests M ↔ P ∈ questions id M := by
    simpa only [Set.image_id] using (cut_test (F := id) (A := M) (P := P))
  constructor
  · exact fun k _ p => by_order.mpr (k _ ((l _).mpr p))
  intro t p m
  obtain ⟨P,rfl⟩ := p.covers
  exact by_order.mp (t _ ((l _).mp m))

theorem comp (a : f ∈ maps B) (b : g ∈ maps B) : f ∘ g ∈ maps B := by
  rw [← close_maps B,closure] at *
  exact comp_acts a b

#print axioms incidence
#print axioms close_tests
#print axioms close_maps
#print axioms face_iff
#print axioms pullback
#print axioms canonical
#print axioms finitary
#print axioms closure
#print axioms comp

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
