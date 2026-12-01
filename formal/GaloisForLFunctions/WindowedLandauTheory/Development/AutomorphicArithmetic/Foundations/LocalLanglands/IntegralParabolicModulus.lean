import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockDeterminantModulus
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralHaar
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentIntegralConjugation

/-! Parabolic determinant moduli are trivial on integral elements.
Their restrictions to coordinate Levis are also trivial on radicals
for other ordered block decompositions. -/

noncomputable section

open Matrix ValuativeRel MeasureTheory
open scoped ValuativeRel NNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

theorem blockDiagonalPart_integral {p : blockParabolic K (parabolicLabel d e)}
    (hp : p.val ∈ localIntegralGL K) : (blockDiagonalPart e p).val ∈ localIntegralGL K := by
  have h (q : blockParabolic K (parabolicLabel d e)) (hq : MatrixValBound K q.val.val 1) :
      MatrixValBound K (blockDiagonalPart e q).val.val 1 := by
    intro i j
    rw [blockDiagonalPart_apply]
    split_ifs
    · exact hq i j
    · rw [map_zero]
      exact zero_le
  let dpart := (blockDiagonalParabolicHom (K := K) e).comp (coordinateLeviOver d e)
  have hi : blockDiagonalPart e p⁻¹ = (blockDiagonalPart e p)⁻¹ := map_inv dpart p
  refine ⟨h p hp.1, ?_⟩
  rw [← Subgroup.coe_inv, ← hi]
  exact h p⁻¹ hp.2

theorem weightedBlockDeterminantModulus_of_integral (a : Fin m → ℤ)
    (x : ∀ j, GL (Fin (d j)) K)
    (hx : ∀ j, x j ∈ localIntegralGL K) : weightedBlockDeterminantModulus d a x = 1 := by
  change (∏ j, (distribHaarChar K).toHomUnits (x j).det ^ a j) = 1
  apply Finset.prod_eq_one
  intro j _
  obtain ⟨u, hu⟩ := localIntegralGL_det_mem_units (hx j)
  rw [← hu]
  have h : (distribHaarChar K).toHomUnits
      (Units.map (algebraMap 𝒪[K] K).toMonoidHom u) = 1 :=
    Units.ext (distribHaarChar_integralUnit u)
  rw [h, _root_.one_zpow]

theorem blockDeterminantModulus_of_integral (x : ∀ j, GL (Fin (d j)) K)
    (hx : ∀ j, x j ∈ localIntegralGL K) : blockDeterminantModulus d x = 1 :=
  weightedBlockDeterminantModulus_of_integral (blockModulusExponent d) x hx

theorem blockParabolicModulus_of_integral {p : blockParabolic K (parabolicLabel d e)}
    (hp : p.val ∈ localIntegralGL K) :
    blockDeterminantModulus d (coordinateLeviOver d e p) = 1 := by
  apply blockDeterminantModulus_of_integral
  intro j
  exact localIntegralGL_of_blockDiagonalGL e (blockDiagonalPart_integral e hp) j

theorem blockParabolicModulus_of_radical {p : blockParabolic K (parabolicLabel d e)}
    (b : Fin n → ℕ) (hp : p.val ∈ blockUnipotentRadical K b) :
    blockDeterminantModulus d (coordinateLeviOver d e p) = 1 := by
  obtain ⟨a, ha⟩ := exists_localDiagPow_conj_integral_of_radical b hp
  let t : blockParabolic K (parabolicLabel d e) :=
    ⟨localDiagPow K a, localDiagPow_mem_blockParabolic (parabolicLabel d e) a⟩
  let χ : blockParabolic K (parabolicLabel d e) →* (ℝ≥0)ˣ :=
    (blockDeterminantModulus (K := K) d).comp (coordinateLeviOver d e)
  have h := blockParabolicModulus_of_integral e (p := t * p * t⁻¹) ha
  change χ (t * p * t⁻¹) = 1 at h
  change χ p = 1
  have he : χ (t * p * t⁻¹) = χ p := by
    rw [map_mul, map_mul, map_inv, mul_right_comm (χ t), mul_inv_cancel, one_mul]
  exact he.symm.trans h

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.blockParabolicModulus_of_radical
