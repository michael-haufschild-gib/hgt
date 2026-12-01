import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicContinuousLeviSplit
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentCompactSubgroups
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegral
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetCoinvariants

/-! The Levi projection kernel carries the intrinsic topology of the
block unipotent radical. Its compact sets admit compact open bounds. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

local notation "γ" => parabolicLabel d e
local notation "Q" => blockParabolic K γ
local notation "N" => MonoidHom.ker (coordinateLeviOver (k := K) d e)
local notation "U" => blockUnipotentRadical K γ

def coordinateLeviKernelEquiv : N ≃ₜ* U where
  toFun p := ⟨p.val.val, (mem_coordinateLeviOver_ker_iff e p.val).mp p.2⟩
  invFun u :=
    ⟨⟨u.val, blockUnipotentRadical_le_blockParabolic γ u.2⟩,
      (mem_coordinateLeviOver_ker_iff e _).mpr u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable [ValuativeRel K] [IsNonarchimedeanLocalField K]

theorem exists_compactOpen_subgroup_coordinateLeviKernel (C : Set N) (hC : IsCompact C) :
    ∃ H : CompactOpenSubgroup N, C ⊆ H.val := by
  let a := coordinateLeviKernelEquiv (K := K) e
  obtain ⟨H, hHc, hHo, hH⟩ := exists_compactOpen_subgroup_of_compact_unipotent (K := K) γ (hC.image a.continuous)
  let J := H.comap a.toMonoidHom
  have hJc : IsCompact (J : Set N) := by
    change IsCompact (a.toHomeomorph ⁻¹' (H : Set U))
    rw [← a.toHomeomorph.image_symm]
    exact hHc.image a.toHomeomorph.symm.continuous
  have hJo : IsOpen (J : Set N) := hHo.preimage a.continuous
  exact ⟨⟨⟨J, hJo⟩, hJc⟩, fun x hx => hH ⟨x, hx, rfl⟩⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_compactOpen_subgroup_coordinateLeviKernel
