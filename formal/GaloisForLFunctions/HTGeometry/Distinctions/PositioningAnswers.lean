import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeOnAnyScale

/-!
# Positioning a finite number of answers

Select distinct positions for different labels. Swaps
can match any second such placement, leaving the exterior
of a region containing both placements fixed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

open Statements.Experiments


theorem Possible.comp (k : Possible r s) (l : Possible r t) : Possible r (s ∘ t) := by
  intro x
  obtain ⟨y,b⟩ := k x
  obtain ⟨z,c⟩ := l y
  exact ⟨z,fun i => (c i).trans (b (t i))⟩

theorem switch_inj (i j : I) : Function.Injective (switch i j) :=
  fun x y e => (switch_cancel i j x).symm.trans ((congrArg _ e).trans (switch_cancel i j y))

theorem AllSwaps.place (h : AllSwaps r) {A : Set (decoded r)}
    {u v : I → decoded r} (m : Function.Injective u) (n : Function.Injective v)
    (a : ∀ i, u i ∈ A) (b : ∀ i, v i ∈ A) {B : Set I} (c : B.Finite) :
    ∃ s, Possible r s ∧ Function.Injective s ∧ (∀ i, i ∉ A → s i = i) ∧
      ∀ j ∈ B, s (u j) = v j := by
  induction B,c using Set.Finite.induction_on with
  | empty => exact ⟨id,possible.mpr ⟨_,interpret_id r⟩,fun _ _ e => e,fun _ _ => rfl,
      fun _ e => e.elim⟩
  | @insert i B l _ ih =>
    obtain ⟨s,k,d,f,g⟩ := ih
    refine ⟨_,(h (s (u i)) (v i)).comp k,(switch_inj _ _).comp d,?_,?_⟩
    · intro x t
      have z : x ≠ s (u i) := fun e => t ((d ((f x t).trans e)).symm ▸ a i)
      rw [Function.comp_apply,f _ t,switch_out z (fun e => t (e.symm ▸ b i))]
    rintro j (rfl|p)
    · exact switch_left _ _
    have e : j ≠ i := fun w => l (w ▸ p)
    have y : s (u j) ≠ v i := fun w => e (n ((g j p).symm.trans w))
    rw [Function.comp_apply,switch_out (fun w => e (m (d w))) y,g j p]

theorem AllSwaps.arrange (h : AllSwaps r) [Finite I]
    {u v : I → decoded r} (m : Function.Injective u) (n : Function.Injective v) (x : X) :
    ∃ y, ∀ i, family r (u i) y = family r (v i) x := by
  obtain ⟨s,k,_,_,g⟩ := h.place m n (A := Set.univ) (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _) Set.finite_univ
  obtain ⟨y,b⟩ := k x
  exact ⟨y,fun i => (b (u i)).trans (congrArg (fun j => family r j x) (g _ (Set.mem_univ _)))⟩

#print axioms Possible.comp
#print axioms switch_inj
#print axioms AllSwaps.place
#print axioms AllSwaps.arrange

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
