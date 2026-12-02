import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OrbitCohomologyShapiro

/-! Evaluation on a fixed factor remains an isomorphism after
transporting its stabilizer to an isomorphic group. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global

universe u

variable {k G H X : Type u} [CommRing k] [Group G] [Group H] [MulAction G X]
  [MulAction.IsPretransitive G X] {M : X → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module k (M x)]
  {ρ : Representation k G (∀ x, M x)} (hρ : PermutesFactors ρ) {x₀ : X} {D : Subgroup G}
  (hD : ∀ g, g ∈ D ↔ g • x₀ = x₀)
  (e : D ≃* H) (τ : Representation k H (M x₀))
  (he : ∀ d a, stabRep ρ hρ x₀ D hD d a = τ (e d) a)
  (f : Rep.res (D.subtype.comp e.symm.toMonoidHom) (Rep.of ρ) ⟶ Rep.of τ)
  (hf : ∀ a : ∀ x, M x, f.hom a = a x₀)

include he hf in
theorem isIso_orbitCohomologyEval_of_mulEquiv (n : ℕ) :
    IsIso (groupCohomology.map (D.subtype.comp e.symm.toMonoidHom) f n) := by
  let S := Rep.of (stabRep ρ hρ x₀ D hD)
  let T := Rep.of τ
  let q := LinearEquiv.refl k (M x₀)
  have hq (d : D) : q.toLinearMap.comp (S.ρ d) = (T.ρ (e d)).comp q.toLinearMap :=
    LinearMap.ext (he d)
  let E := orbitGroupCohomologyIso hρ hD n ≪≫
    groupCohomology.mapIso (A := T) (B := S) e q hq n
  suffices h : groupCohomology.map (D.subtype.comp e.symm.toMonoidHom) f n = E.hom by
    rw [h]
    infer_instance
  change groupCohomology.map _ f n =
    groupCohomology.map D.subtype (orbitProj hρ hD) n ≫
      groupCohomology.map e.symm.toMonoidHom _ n
  rw [← groupCohomology.map_comp]
  exact groupCohomology.map_congr rfl (LinearMap.ext hf) n

end GroundTheory.ProfCoh
