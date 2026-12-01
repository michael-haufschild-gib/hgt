import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.QuasicoherentCohomology.HodgeTrace
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! A finite étale map of constant degree has that degree as the trace
of its unit on each affine chart. Hence its Hodge pullback is injective
whenever the degree is invertible in the coefficient field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace GlobalTheory.SchemeCohomology

private theorem isPullback_affineSectionMap {X Y : Scheme} (f : Y ⟶ X) (U : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    IsPullback hV.fromSpec (Spec.map (f.app U)) f hU.fromSpec := by
  refine (isPullback_morphismRestrict f U).flip.of_iso hV.isoSpec (Iso.refl _) hU.isoSpec
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, hV.isoSpec_hom_fromSpec]
  · change f ∣_ U ≫ U.toSpecΓ = (f ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (f.app U)
    exact (Scheme.Opens.toSpecΓ_naturality f U).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, hU.isoSpec_hom_fromSpec]

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {f : Y ⟶ X} [IsFinite f] [Etale f]

theorem affineSectionTrace_one_of_constant_rank {d : ℕ} (hd : ∀ x : X, f.finrank x = d)
    {U : X.Opens} (hU : IsAffineOpen U) : affineSectionTrace (f := f) s t hU 1 = d := by
  let A := SectionRing s U
  let B := SectionRing t (f ⁻¹ᵁ U)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  haveI : Module.Finite A B := f.finite_app U hU
  haveI : Algebra.Etale A B := by
    have h := f.etale_appLE hU (hU.preimage f) le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h
    exact h
  change finiteEtaleAlgebraTrace A B 1 = d
  haveI : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  haveI : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  change projectiveAlgebraTrace A B 1 = d
  apply projectiveAlgebraTrace_one
  intro p
  have he := Scheme.Hom.finrank_of_isPullback _ _ f _
    (isPullback_affineSectionMap f U hU (hU.preimage f)) p
  rw [← Scheme.Hom.finrank_SpecMap_algebraMap A B p]
  exact he.trans (hd _)

theorem hodgePullback_injective_of_constant_rank (hf : f ≫ s = t) (p q d : ℕ)
    (hd : ∀ x : X, f.finrank x = d) (hd' : (d : k) ≠ 0) :
    Function.Injective (hodgePullback hf p q) := by
  intro x y he
  have hr (z : HodgeCohomology s p q) :
      hodgeTrace hf p q (hodgePullback hf p q z) = (d : k) • z := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hodgeTrace_hodgePullback_of_trace_one hf p q d
      (fun _ hU => affineSectionTrace_one_of_constant_rank hd hU) z
  have h := (hr x).symm.trans ((congrArg (hodgeTrace hf p q) he).trans (hr y))
  exact (smul_right_injective (HodgeCohomology s p q) hd') h

end GlobalTheory.SchemeCohomology

#print axioms GlobalTheory.SchemeCohomology.hodgePullback_injective_of_constant_rank
