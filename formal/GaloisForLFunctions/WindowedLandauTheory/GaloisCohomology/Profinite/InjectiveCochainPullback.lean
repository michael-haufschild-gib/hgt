import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! Pullback along a surjective group map and an injective coefficient
map is injective in every cochain degree. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)

theorem cochainsMapAlong_f_injective (hφs : Function.Surjective φ) (hfi : Function.Injective f.hom)
    (n : ℕ) : Function.Injective ((cochainsMapAlong φ hφ f).f n).hom := by
  intro x y h
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι A).f n)).1 inferInstance
  funext τ
  let σ := Function.surjInv hφs ∘ τ
  have hσ : (⇑φ ∘ σ) = τ := funext fun i => Function.surjInv_eq hφs (τ i)
  have h' := congrArg ((cochainsComplexι B).f n).hom h
  rw [cochainsComplexι_cochainsMapAlong_apply, cochainsComplexι_cochainsMapAlong_apply] at h'
  have hv := congrFun h' σ
  dsimp only at hv
  rw [hσ] at hv
  exact hfi hv

end GroundTheory.ProfCoh
