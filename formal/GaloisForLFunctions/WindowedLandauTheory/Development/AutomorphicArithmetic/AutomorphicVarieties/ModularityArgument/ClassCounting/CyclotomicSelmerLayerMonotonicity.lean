import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerSelmerCokernel

/-! The Selmer length grows along the cyclotomic tower because the quotient by the higher power of the twisted action surjects onto the base quotient. -/

noncomputable section

open NumberField UpperTheory.V.Kum UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Tower

theorem shaInv_le_cyclotomicLayer (L : Type) [Field L] [NumberField L]
    (l : ℕ) [Fact l.Prime] (hμ : HasMuQ l L) {e : ℤ} (he : e ≠ 0) (m : ℕ) :
    shaInv L l e ≤ shaInv (Fn L (AlgebraicClosure L) l (cZero l L + m)) l e := by
  let Ω := AlgebraicClosure L
  obtain ⟨g, -, hg, hroot⟩ := exists_cycZ_generator L Ω l hμ
  have hbot := cyclotomicLayer_eq_bot_of_has_roots (Ω := Ω) l (cZero l L) hroot
  let iso : Fn L Ω l (cZero l L) ≃ₐ[L] L :=
    (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv L Ω)
  have h₀ := shaInv_cyclotomicLayer_eq_cokLen l hμ hg he 0
  rw [Nat.add_zero, pow_zero, pow_one] at h₀
  rw [← shaInv_congr iso.toRingEquiv e, h₀, shaInv_cyclotomicLayer_eq_cokLen l hμ hg he m]
  generalize cyclotomicDualTwist l l e g = T
  have hsub : LinearMap.range (T ^ l ^ m - 1) ≤ LinearMap.range (T - 1) := by
    rw [← mul_geom_sum T (l ^ m), Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  exact Module.length_le_of_surjective (Submodule.factor hsub) (Submodule.factor_surjective hsub)

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.shaInv_le_cyclotomicLayer
