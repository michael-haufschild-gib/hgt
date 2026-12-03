import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitRepresentatives
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A residue character with open kernel factors faithfully through a finite Galois layer. -/

namespace GroundTheory.ProfCoh

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] {n : ℕ}

theorem exists_faithful_finite_residue_character
    (ψ : Gal(Ω/K) →* Multiplicative (ZMod n)) (hψ : IsOpen (ψ.ker : Set Gal(Ω/K))) :
    ∃ (E : FiniteGaloisIntermediateField K Ω) (c : Additive Gal(E.toIntermediateField/K) →+ ZMod n),
      Function.Injective c ∧
        ∀ σ : Gal(Ω/K), c (Additive.ofMul (AlgEquiv.restrictNormalHom E.toIntermediateField σ)) =
          (ψ σ).toAdd := by
  let U : OpenNormalSubgroup Gal(Ω/K) :=
    { toSubgroup := ψ.ker
      isOpen' := hψ
      isNormal' := inferInstance }
  let E := fixedFiniteGalois U
  let e : (Gal(Ω/K) ⧸ ψ.ker) ≃* Gal(E.toIntermediateField/K) := quotientEquivGal U
  let r := QuotientGroup.quotientKerEquivRange ψ
  let c := (ψ.range.subtype.comp (r.toMonoidHom.comp e.symm.toMonoidHom)).toAdditive
  refine ⟨E, c, Subtype.val_injective.comp (r.injective.comp e.symm.injective), fun σ => ?_⟩
  have hr : e (σ : Gal(Ω/K) ⧸ ψ.ker) = AlgEquiv.restrictNormalHom E.toIntermediateField σ :=
    quotientEquivGal_mk_eq_restrictNormalHom U σ
  change ((r (e.symm (AlgEquiv.restrictNormalHom E.toIntermediateField σ)) : ψ.range) :
    Multiplicative (ZMod n)).toAdd = _
  rw [← hr, e.symm_apply_apply]
  rfl

end GroundTheory.ProfCoh
