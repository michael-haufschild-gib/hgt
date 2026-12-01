import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem

/-! Evaluation of a continuous action along two continuous maps is
continuous. This also gives continuity after restriction. -/

namespace ReciprocityTheory.Gal

theorem ContAction.continuous_eval {R G M X : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace X]
    {ρ : Representation R G M} (hρ : ContAction ρ) {f : X → G} {g : X → M}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => ρ (f x) (g x)) :=
  (show Continuous (fun p : G × M => ρ p.1 p.2) from hρ).comp (hf.prodMk hg)

theorem ContAction.comp_monoidHom {R G H M : Type*} [CommRing R] [Group G] [Group H]
    [AddCommGroup M] [Module R M] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M]
    {ρ : Representation R G M} (hρ : ContAction ρ) {φ : H →* G} (hφ : Continuous φ) :
    ContAction (ρ.comp φ) :=
  hρ.continuous_eval (hφ.comp continuous_fst) continuous_snd

end ReciprocityTheory.Gal
