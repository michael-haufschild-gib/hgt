import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerSelmerCokernel
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.CyclotomicDualUnipotence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.CyclotomicCokernelCentres

/-! The finite-centre and layer-growth bounds for twisted cokernels
give the corresponding bounds on Selmer length. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V UpperTheory.V.Kum UpperTheory.V.PropA UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Tower

private theorem shaInv_eq_twLen_of_layer
    {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (hF : HasMuQ l F)
    {γ : G F (AlgebraicClosure F)} (hγ : IsLevel l (cycZ F _ l γ : ℤ_[l]) (cZero l F))
    {e : ℕ} (he : 0 < e) {m : ℕ} {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hE : IsLayer l m F E) :
    shaInv E l (e : ℤ) =
      twLen (cyclotomicDualRepresentation l l γ) (cycZ F _ l γ : ℤ_[l]) e m := by
  obtain ⟨i⟩ := nonempty_cyclotomicLayer_algEquiv (Ω := AlgebraicClosure F) hF hE
  rw [shaInv_congr i.toRingEquiv, shaInv_cyclotomicLayer_eq_cokLen l hF hγ (by exact_mod_cast he.ne'),
    cyclotomicDualTwist_apply, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem exists_cyclotomicSelmer_centres {F : Type} [Field F] [NumberField F]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {R : ℕ} (hR : GenLE ℤ_[l] (XP l F) R) :
    ∃ s : Fin R → ℤ_[l], ∀ (e m B : ℕ), 0 < e →
      (∀ i, (l : ℝ) ^ (-(B : ℤ)) ≤ ‖s i - e‖) →
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], IsLayer l m F E →
        shaInv E l (e : ℤ) ≤ ((R * (max m (jZero l R) + cZero l F + B) : ℕ) : ℕ∞) := by
  obtain ⟨γ, -, hγ, -⟩ := exists_cycZ_generator F (AlgebraicClosure F) l hF
  have hU := cyclotomicDual_unipotent l l (cZero l F) γ hγ hR.finite
  obtain ⟨s, hs⟩ := exists_centres_norm hR hU hγ
  refine ⟨s, fun e m B he hB E _ _ _ hE => ?_⟩
  rw [shaInv_eq_twLen_of_layer hF hγ he hE]
  exact hs e m B hB

theorem cyclotomicSelmer_growth {F E E' : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Field E'] [NumberField E'] [Algebra F E']
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {R : ℕ} (hR : GenLE ℤ_[l] (XP l F) R)
    {e m : ℕ} (he : 0 < e) (hE : IsLayer l m F E) (hE' : IsLayer l (jZero l R) F E') :
    shaInv E l (e : ℤ) ≤ shaInv E' l (e : ℤ) + ((R * (m - jZero l R) : ℕ) : ℕ∞) := by
  obtain ⟨γ, -, hγ, -⟩ := exists_cycZ_generator F (AlgebraicClosure F) l hF
  have hU := cyclotomicDual_unipotent l l (cZero l F) γ hγ hR.finite
  rw [shaInv_eq_twLen_of_layer hF hγ he hE, shaInv_eq_twLen_of_layer hF hγ he hE']
  exact twLen_le_growth hR hU hγ e m

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.exists_cyclotomicSelmer_centres
#print axioms UpperTheory.V.Tower.cyclotomicSelmer_growth
