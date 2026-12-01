import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetCoinvariants

/-! A stable filtration passes to the Jacquet module by taking its
image under the Jacquet quotient. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Fin n → ℕ) (π : Representation ℂ (GL (Fin n) K) V)

def jacquetSupportImage (U : Submodule ℂ V) : Submodule ℂ (JacquetModule b π) :=
  U.map (jacquetMap b π).toLinearMap

theorem jacquetSupportImage_mono : Monotone (jacquetSupportImage b π) :=
  fun _ _ h => Submodule.map_mono h

theorem jacquetSupportImage_bot : jacquetSupportImage b π ⊥ = ⊥ := by
  rw [jacquetSupportImage, Submodule.map_bot]

theorem jacquetSupportImage_top : jacquetSupportImage b π ⊤ = ⊤ := by
  rw [jacquetSupportImage, Submodule.map_top, LinearMap.range_eq_top]
  exact jacquetMap_surjective b π

theorem jacquetSupportImage_le_comap {U : Submodule ℂ V} (q : blockParabolic K b)
    (hU : U ≤ U.comap (π q.val)) :
    jacquetSupportImage b π U ≤ (jacquetSupportImage b π U).comap (jacquetAction b π q) := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨π q.val u, hU hu, ?_⟩
  exact IntertwiningMap.isIntertwining _ _ (jacquetMap b π) q u

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.jacquetSupportImage_le_comap
