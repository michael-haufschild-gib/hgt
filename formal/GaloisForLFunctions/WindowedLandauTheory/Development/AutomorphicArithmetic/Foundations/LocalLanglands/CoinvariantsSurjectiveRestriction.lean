import Mathlib.RepresentationTheory.Coinvariants

/-! Restriction along a surjective homomorphism leaves the
coinvariant relations unchanged. -/

namespace Representation.Coinvariants

variable {R H G V : Type*} [CommRing R] [Monoid H] [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V)
    (f : H →* G)

theorem ker_comp_eq_of_surjective (hf : Function.Surjective f) : ker (ρ.comp f) = ker ρ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨h, v⟩, rfl⟩
    exact sub_mem_ker (ρ := ρ) (f h) v
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, v⟩, rfl⟩
    obtain ⟨h, rfl⟩ := hf g
    exact sub_mem_ker (ρ := ρ.comp f) h v

def equivOfSurjective (hf : Function.Surjective f) : Coinvariants (ρ.comp f) ≃ₗ[R] Coinvariants ρ :=
  Submodule.quotEquivOfEq _ _ (ker_comp_eq_of_surjective ρ f hf)

@[simp] theorem equivOfSurjective_mk (hf : Function.Surjective f) (v : V) :
    equivOfSurjective ρ f hf (mk (ρ.comp f) v) = mk ρ v :=
  Submodule.quotEquivOfEq_mk _ _ _ v

end Representation.Coinvariants

#print axioms Representation.Coinvariants.equivOfSurjective
