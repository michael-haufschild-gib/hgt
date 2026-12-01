import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalBlockDeterminants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockRadicalRootExponents
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalDiagonalHaarValue

/-! The modulus character of a block parabolic is the product of
the additive Haar moduli of its block determinants, with exponents
given by the dimensions on either side of the block. -/

noncomputable section

open Matrix ValuativeRel MeasureTheory
open scoped NNReal ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} (d : Fin m → ℕ) (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

def blockRelationExponent (B : Fin m → Fin m → Prop) [DecidableRel B] (j : Fin m) : ℤ :=
  (∑ k ∈ Finset.univ.filter (B j), (d k : ℤ)) -
    ∑ k ∈ Finset.univ.filter (fun k => B k j), (d k : ℤ)

def weightedBlockDeterminantModulus (a : Fin m → ℤ) : (∀ j, GL (Fin (d j)) K) →* (ℝ≥0)ˣ where
  toFun g := ∏ j, (distribHaarChar K).toHomUnits (g j).det ^ a j
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]

def blockModulusExponent (j : Fin m) : ℤ := blockRelationExponent d (· < ·) j

def blockDeterminantModulus : (∀ j, GL (Fin (d j)) K) →* (ℝ≥0)ˣ :=
  weightedBlockDeterminantModulus d (blockModulusExponent d)

private theorem prod_zpow_eq_zpow_sum {U ι : Type*} [CommGroup U] [Fintype ι]
    (u : U) (a : ι → ℤ) :
    (∏ i, u ^ a i) = u ^ ∑ i, a i := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add]

theorem weightedBlockDeterminantModulus_diagonal
    (B : Fin m → Fin m → Prop) [DecidableRel B] (a : Fin n → ℤ) :
    let g := fun j => localDiagPow K (fun i : Fin (d j) => a (e ⟨j, i⟩))
    (weightedBlockDeterminantModulus d (blockRelationExponent d B) g : ℝ≥0) =
      ∏ s : {p : Fin n × Fin n // B (e.symm p.1).1 (e.symm p.2).1},
        diagonalHaarValue K (a s.val.1) / diagonalHaarValue K (a s.val.2) := by
  intro g
  let u := Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K)
  let μ : Kˣ →* (ℝ≥0)ˣ := (distribHaarChar K).toHomUnits
  let A := μ u
  have hval (t : ℤ) : diagonalHaarValue K t = (A ^ t : (ℝ≥0)ˣ).val := by
    change (μ (u ^ t)).val = _
    rw [map_zpow]
  have hL : weightedBlockDeterminantModulus d (blockRelationExponent d B) g =
      A ^ (∑ j, blockRelationExponent d B j * ∑ i : Fin (d j), a (e ⟨j, i⟩)) := by
    change (∏ j, μ (localDiagPow K _).det ^ blockRelationExponent d B j) = _
    rw [← prod_zpow_eq_zpow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [localDiagPow_det, map_prod]
    simp only [map_zpow]
    rw [prod_zpow_eq_zpow_sum, _root_.zpow_mul']
  rw [hL, show (∑ j, blockRelationExponent d B j * ∑ i : Fin (d j), a (e ⟨j, i⟩)) =
      (∑ s : {p : Fin n × Fin n // B (e.symm p.1).1 (e.symm p.2).1},
        (a s.val.1 - a s.val.2)) from (sum_blockRelation_root_exponents e B a).symm]
  rw [← prod_zpow_eq_zpow_sum]
  change (Units.coeHom ℝ≥0) (∏ s, _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hval, hval, Units.coeHom_apply, ← Units.val_div_eq_div_val, div_eq_mul_inv, ← _root_.zpow_sub]

theorem blockDeterminantModulus_diagonal (a : Fin n → ℤ) :
    let g := fun j => localDiagPow K (fun i : Fin (d j) => a (e ⟨j, i⟩))
    (blockDeterminantModulus d g : ℝ≥0) =
      ∏ s : {p : Fin n × Fin n // parabolicLabel d e p.1 < parabolicLabel d e p.2},
        diagonalHaarValue K (a s.val.1) / diagonalHaarValue K (a s.val.2) :=
  weightedBlockDeterminantModulus_diagonal d e (· < ·) a

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.blockDeterminantModulus_diagonal
