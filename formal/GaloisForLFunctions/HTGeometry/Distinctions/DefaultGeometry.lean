import GaloisForLFunctions.HTGeometry.Distinctions.CommonDefaults

/-!
# Defaults form a face of the answer cube

Two possible defaults can differ only where either answer can
be substituted unconditionally. For finitely many places these
directions give an entire direct factor, and all its points
are possible defaults.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {o u : Set I} {f g : Set I → Set I} {P : Set I → Set I → Set I}

def flexible (C : Set (Set I)) :=
  {i | ∀ S ∈ C, ∀ T, T ∈ block entry ({i} : Set I)ᶜ S → T ∈ C}

theorem choices_at : i ∈ flexible C ↔ ∀ o, Allowed C ({i} : Set I)ᶜ o := by
  constructor
  · exact fun h o S s => h S s _ (patch_in _ o _)
  intro h S s T k
  have e := patch_eq k (o := T) (fun _ _ => (entry _).refl T)
  exact e.symm ▸ h T S s

theorem either_default (a : Allowed C ({i} : Set I)ᶜ o)
    (b : Allowed C ({i} : Set I)ᶜ u) (d : i ∈ toggle u o) : i ∈ flexible C := by
  apply choices_at.mpr
  intro T
  by_cases h : i ∈ T ↔ i ∈ o
  · apply a.change
    rw [compl_compl,match_iff]
    rintro _ rfl; exact h
  apply b.change
  rw [compl_compl,match_iff]
  rintro _ rfl
  rw [mem_toggle] at d
  tauto

theorem centers [Finite I] (a : Center C o) :
    Center C u ↔ toggle u o ⊆ flexible C := by
  refine ⟨fun b i d => either_default (a _) (b _) d,fun s => single_center.mpr fun i => ?_⟩
  by_cases k : i ∈ flexible C
  · exact choices_at.mp k u
  apply (a _).change
  rw [compl_compl,match_iff]
  rintro _ rfl
  exact not_not.mp fun n => k (s n)

theorem flexible_patch [Finite I] (l : A ⊆ flexible C) (o : Set I) : Allowed C Aᶜ o := by
  have s := Set.toFinite A
  induction A,s using Set.Finite.induction_on with
  | empty =>
    intro S h
    simpa [patch] using h
  | @insert i A _ _ ih =>
    rw [show (insert i A)ᶜ = ({i} : Set I)ᶜ ∩ Aᶜ by ext; simp]
    exact (choices_at.mp (l (.inl rfl)) _).meet (ih (fun _ k => l (.inr k)))

theorem largest_factor [Finite I] :
    (∀ o, Allowed C Aᶜ o) ↔ A ⊆ flexible C := by
  refine ⟨fun a i m S s T t => ?_,flexible_patch⟩
  have k : T ∈ block entry Aᶜ S := fun j n => t j (fun y => n ((Set.mem_singleton_iff.mp y).symm ▸ m))
  have e := patch_eq k (o := T) (fun _ _ => (entry _).refl T)
  exact e.symm ▸ a T S s

theorem flexible_factor [Finite I] (S : Set I) :
    S ∈ C ↔ S \ flexible C ∈ C := by
  have l := flexible_patch (C := C) (A := flexible C) Set.Subset.rfl
  constructor
  · intro s
    have e : patch (flexible C)ᶜ ∅ S = S \ flexible C := by ext; simp [patch]
    exact e ▸ l ∅ S s
  intro s
  have e : patch (flexible C)ᶜ S (S \ flexible C) = S := by
    ext i
    by_cases t : i ∈ flexible C <;> simp [patch,t]
  exact e ▸ l S _ s

#print axioms choices_at
#print axioms either_default
#print axioms centers
#print axioms flexible_patch
#print axioms largest_factor
#print axioms flexible_factor

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
