import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyExactSequence

/-! The connecting map is invertible when both adjacent cohomology groups vanish. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : ShortComplex (Rep.{u} k G)} [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂] [IsDiscreteRep X.X₃]

theorem isIso_δ_of_isZero (hX : X.ShortExact) (n : ℕ) (h₁ : IsZero (cohomology X.X₂ (n + 1)))
    (h₂ : IsZero (cohomology X.X₂ (n + 1 + 1))) : IsIso (δ hX (n + 1) (n + 1 + 1) rfl) := by
  have hm : Mono (δ hX (n + 1) (n + 1 + 1) rfl) :=
    (cohomology_exact₃ hX (n + 1) (n + 1 + 1) rfl).mono_g (h₁.eq_of_src _ _)
  have he : Epi (δ hX (n + 1) (n + 1 + 1) rfl) :=
    (cohomology_exact₁ hX (n + 1) (n + 1 + 1) rfl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end GroundTheory.ProfCoh
