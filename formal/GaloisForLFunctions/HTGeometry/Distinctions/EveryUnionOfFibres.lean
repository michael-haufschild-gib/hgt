import GaloisForLFunctions.HTGeometry.Distinctions.CopyingInsideTheImage

/-!
# Which singular substitutions are possible?

No nonconstant correlation between the image questions can
survive a collision under symmetry. For a closed table this
makes every union of substitution fibres a recorded pattern.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem Symmetric.shatters [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (z : ClosedPatterns a) (t : Valid a s) (n : ¬ Function.Injective s)
    (k : U.Finite) (e : U ⊆ Set.range s) (V : Set Q) :
    ∃ T, Pattern a T ∧ ∀ i ∈ U, i ∈ T ↔ i ∈ V := by
  by_cases f : ∃ i ∈ U, i ∈ V
  case neg => exact ⟨_,(h.extremes d z t n).1,fun i m =>
    iff_of_false (Set.notMem_empty _) (fun u => f ⟨i,m,u⟩)⟩
  by_cases g : ∃ j ∈ U, j ∉ V
  case neg => exact ⟨_,(h.extremes d z t n).2,fun i m =>
    iff_of_true (Set.mem_univ _) (by_contra fun u => g ⟨i,m,u⟩)⟩
  obtain ⟨i,u,p⟩ := f
  obtain ⟨j,v,q⟩ := g
  obtain ⟨T,w,b,c⟩ := h.oriented d (show i ≠ j from fun l => q (l ▸ p))
  suffices m : ∀ W : Set Q, W.Finite → W ⊆ U → ∃ R, Pattern a R ∧ i ∈ R ∧ j ∉ R ∧
      ∀ x ∈ W, x ∈ R ↔ x ∈ V by
    obtain ⟨R,r,_,_,l⟩ := m U k Set.Subset.rfl
    exact ⟨R,r,l⟩
  intro W l
  induction W,l using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨_,w,b,c,fun _ m => m.elim⟩
  | @insert x W y _ ih =>
    intro o
    obtain ⟨R,r,a₁,a₂,a₃⟩ := ih (fun _ m => o (.inr m))
    by_cases l : x ∈ R ↔ x ∈ V
    · refine ⟨R,r,a₁,a₂,?_⟩
      rintro m (rfl|s)
      · exact l
      exact a₃ _ s
    have l₁ : i ≠ x := fun t => l (t ▸ iff_of_true a₁ p)
    have l₂ : j ≠ x := fun t => l (t ▸ iff_of_false a₂ q)
    have b : ∃ m ∈ U, x ≠ m ∧ (m ∈ R ↔ x ∈ V) := by
      by_cases e : x ∈ V
      · exact ⟨i,u,l₁.symm,iff_of_true a₁ e⟩
      exact ⟨j,v,l₂.symm,iff_of_false a₂ e⟩
    obtain ⟨m,o₁,o₂,o₃⟩ := b
    obtain ⟨g,s,t⟩ := h.local_copy t n k e o₁ o₂
    refine ⟨_,s _ r,?_,?_,?_⟩
    · rw [Set.mem_preimage,t i u,unchanged l₁]; exact a₁
    · rw [Set.mem_preimage,t j v,unchanged l₂]; exact a₂
    rintro m (rfl|l)
    · rw [Set.mem_preimage,t _ (o (.inl rfl)),sends]
      exact o₃
    rw [Set.mem_preimage,t _ (o (.inr l)),unchanged (show m ≠ x from fun w => y (w ▸ l))]
    exact a₃ _ l

theorem singular [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (z : ClosedPatterns a) (n : ¬ Function.Injective s) :
    Valid a s ↔ ∀ U, Pattern a (s ⁻¹' U) := by
  refine ⟨fun t U => ?_,fun m V _ => m V⟩
  apply z
  intro V k
  obtain ⟨R,r,l⟩ := h.shatters d z t n (k.image s) (Set.image_subset_range s V) U
  exact ⟨_,t _ r,fun i p => l _ (Set.mem_image_of_mem _ p)⟩

#print axioms Symmetric.shatters
#print axioms singular

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
