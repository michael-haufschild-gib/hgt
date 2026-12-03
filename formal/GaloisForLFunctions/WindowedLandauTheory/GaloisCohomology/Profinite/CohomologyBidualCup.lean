import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualCoefficients
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DegreeOneCupSkewSymmetry
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DegreeZeroCupSymmetry

/-! Transposition of the coefficient evaluation cup agrees with the cup
of the dual and bidual, with the sign in degree one. -/

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory TensorProduct

universe u

variable {k G : Type u} [CommRing k] [Group G] (D M : Rep.{u} k G)

private theorem equivariant_dualEval (g : G) (a : M) (b : dualRep D M) :
    dualEvalBilin D M (M.ρ g a) ((dualRep D M).ρ g b) =
      D.ρ g (dualEvalBilin D M a b) := by
  change D.ρ g (b (M.ρ g⁻¹ (M.ρ g a))) = D.ρ g (b a)
  rw [Representation.inv_self_apply]

private theorem tensorHom_toDualDual_evalPairing :
    (𝟙 (dualRep D M) ⊗ₘ toDualDual D M) ≫ evalPairing D (dualRep D M) =
      pairingHom (dualEvalBilin D M).flip (fun g b a => equivariant_dualEval D M g a b) := by
  refine Rep.Hom.ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun f m => ?_))
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep D] [IsDiscreteRep M]
  [IsDiscreteRep (dualRep D M)] [IsDiscreteRep (dualRep D (dualRep D M))]

private theorem cupPairing_dual_transpose {s r m : ℕ} (h : s + r = m)
    (x : cohomology M r) (y : cohomology (dualRep D M) s) :
    cupPairing (evalPairing D (dualRep D M)) h y (cohomologyMap (toDualDual D M) r x) =
      cupPairing (pairingHom (dualEvalBilin D M).flip (fun g b a => equivariant_dualEval D M g a b))
        h y x := by
  have hpair := cupPairing_cohomologyMap (evalPairing D (dualRep D M)) (𝟙 _) (toDualDual D M) h y x
  rw [cohomologyMap_id, tensorHom_toDualDual_evalPairing] at hpair
  exact hpair

variable {n : ℕ} (t : cohomology D 2 →+ ZMod n)

theorem dualityMap_one_transpose
    (x : cohomology M 1) (y : cohomology (dualRep D M) 1) :
    dualityMap D (rfl : 1 + 1 = 2) t M x y =
      -dualityMap D (rfl : 1 + 1 = 2) t (dualRep D M) y (cohomologyMap (toDualDual D M) 1 x) := by
  rw [dualityMap_apply, dualityMap_apply, cupPairing_dual_transpose, ← map_neg]
  apply congrArg t
  exact cupPairing_one_swap (A := M) (B := dualRep D M) (C := D) (dualEvalBilin D M) (equivariant_dualEval D M) x y

theorem dualityMap_two_transpose
    (x : cohomology M 2) (y : cohomology (dualRep D M) 0) :
    dualityMap D (rfl : 2 + 0 = 2) t M x y =
      dualityMap D (rfl : 0 + 2 = 2) t (dualRep D M) y (cohomologyMap (toDualDual D M) 2 x) := by
  rw [dualityMap_apply, dualityMap_apply, cupPairing_dual_transpose]
  apply congrArg t
  exact (cupPairing_zero_swap (A := dualRep D M) (B := M) (C := D) (dualEvalBilin D M).flip
    (fun g b a => equivariant_dualEval D M g a b) y x).symm

end GroundTheory.ProfCoh
