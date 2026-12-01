import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentIntegralConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellLeviSplit
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicKernelTopology
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternRelativeVolume
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelQuotientVolumeNormalization

/-! The kernel and inducing intersection in the Bruhat cell use the
same integral matrix chart. Their relative volumes under diagonal
conjugation give the quotient-volume character. -/

noncomputable section

open Matrix Representation MeasureTheory ValuativeRel
open scoped ValuativeRel NNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)
    (β : Fin n → ℕ) (w : Equiv.Perm (Fin n))

local notation "γ" => parabolicLabel d e
local notation "δ" => β ∘ w
local notation "Q" => blockParabolic K γ
local notation "f" => (coordinateLeviOver (k := K) d e)
local notation "U" => blockUnipotentRadical K γ
local notation "A" => cellIntersection (blockParabolic K β) Q (blockPermMatrix K w)
local notation "N" => MonoidHom.ker f
local notation "I" => localIntegralGL (n := Fin n) K

private abbrev coordinateKernelInclusion : N →* GL (Fin n) K :=
  (Q).subtype.comp (N).subtype

private theorem coordinateKernelInclusion_range :
    (coordinateKernelInclusion (K := K) e).range = U := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact (coordinateLeviKernelEquiv e x).2
  · intro hg
    exact ⟨(coordinateLeviKernelEquiv (K := K) e).symm ⟨g, hg⟩, rfl⟩

private def integralCoordinateKernel : CompactOpenSubgroup N := by
  let κ := coordinateKernelInclusion (K := K) e
  let a := coordinateLeviKernelEquiv (K := K) e
  let H := (I).comap κ
  have ho : IsOpen (H : Set N) :=
    (isOpen_localIntegralGL (K := K) (n := n)).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hu : IsClosed (U : Set (GL (Fin n) K)) := isClosed_localBlockUnipotentRadical γ
  have hc : IsCompact (((I).subgroupOf U : Subgroup U) : Set U) :=
    hu.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_localIntegralGL K)
  refine ⟨⟨H, ho⟩, ?_⟩
  change IsCompact (a.toHomeomorph ⁻¹' (((I).subgroupOf U : Subgroup U) : Set U))
  rw [← a.toHomeomorph.image_symm]
  exact hc.image a.toHomeomorph.symm.continuous

private theorem integralCoordinateKernel_map :
    (integralCoordinateKernel (K := K) e).val.toSubgroup.map (coordinateKernelInclusion e) = U ⊓ I := by
  change ((I).comap (coordinateKernelInclusion e)).map (coordinateKernelInclusion e) = _
  rw [Subgroup.map_comap_eq, coordinateKernelInclusion_range]

private theorem bruhatFibreSubgroup_map :
    (cellIntersection A N 1).map (coordinateKernelInclusion e) = blockParabolic K δ ⊓ U := by
  have he : cellIntersection A N 1 = (blockParabolic K δ).comap (coordinateKernelInclusion e) := by
    ext x
    change (1 : Q) * x.val * (1 : Q)⁻¹ ∈ A ↔ x.val.val ∈ blockParabolic K δ
    rw [inv_one, one_mul, mul_one]
    exact conj_blockPermMatrix_mem_blockUpper_iff w
  rw [he, Subgroup.map_comap_eq, coordinateKernelInclusion_range, inf_comm]

def bruhatCellDiagonal (a : Fin n → ℤ) : A :=
  ⟨⟨localDiagPow K a, localDiagPow_mem_blockParabolic γ a⟩,
    (conj_blockPermMatrix_mem_blockUpper_iff w).mpr (localDiagPow_mem_blockParabolic δ a)⟩

/-- Diagonal values of the Bruhat-cell quotient-volume character are the ratio
of the relative volumes for the unipotent kernel and the inducing intersection. -/
theorem bruhatCellQuotientVolume_diagonal (J : CompactOpenSubgroup N) (a : Fin n → ℤ) :
    kernelQuotientVolumeCharacter A f J (bruhatCellDiagonal e β w a) =
      (quotientRelativeVolume (blockParabolic K δ ⊓ U) (U ⊓ I)
        ((U ⊓ I).map (MulAut.conj (localDiagPow K a)).toMonoidHom) : ℂ) := by
  let κ := coordinateKernelInclusion (K := K) e
  let H := integralCoordinateKernel (K := K) e
  let g := bruhatCellDiagonal (K := K) e β w a
  rw [kernelQuotientVolumeCharacter_eq_of_reference A f J H]
  have hκ : Function.Injective κ := Subtype.val_injective.comp Subtype.val_injective
  let q := kernelConjugation f g.val
  let c := (MulAut.conj (localDiagPow K a)).toMonoidHom
  have he : κ.comp q.toMonoidHom = c.comp κ := by ext x; rfl
  apply congrArg Complex.ofReal
  change quotientRelativeVolume (cellIntersection A N 1) H.val.toSubgroup
      (H.val.toSubgroup.map q.toMonoidHom) = _
  have hmap : (H.val.toSubgroup.map q.toMonoidHom).map κ = (H.val.toSubgroup.map κ).map c := by
    calc
      _ = H.val.toSubgroup.map (κ.comp q.toMonoidHom) := Subgroup.map_map _ _ _
      _ = H.val.toSubgroup.map (c.comp κ) := congrArg (H.val.toSubgroup.map) he
      _ = _ := (Subgroup.map_map _ _ _).symm
  refine (quotientRelativeVolume_map_injective κ hκ _ _ _).symm.trans ?_
  rw [hmap, bruhatFibreSubgroup_map (K := K) e β w, integralCoordinateKernel_map (K := K) e]

/-- The quotient-volume character is trivial on integral elements of
the inducing intersection. -/
theorem bruhatCellQuotientVolume_eq_one_of_integral (J : CompactOpenSubgroup N)
    (g : A) (hg : g.val.val ∈ I) : kernelQuotientVolumeCharacter A f J g = 1 := by
  let H := integralCoordinateKernel (K := K) e
  let q := kernelConjugation f g.val
  have h : H.val.toSubgroup.map q.toMonoidHom = H.val.toSubgroup := by
    ext n
    constructor
    · rintro ⟨v, hv, rfl⟩
      change g.val.val * v.val.val * g.val.val⁻¹ ∈ I
      exact (I).mul_mem ((I).mul_mem hg hv) ((I).inv_mem hg)
    · intro hn
      refine ⟨q.symm n, ?_, q.apply_symm_apply n⟩
      change g.val.val⁻¹ * n.val.val * g.val.val ∈ I
      exact (I).mul_mem ((I).mul_mem ((I).inv_mem hg) hn) hg
  rw [kernelQuotientVolumeCharacter_eq_of_reference A f J H]
  change (quotientRelativeVolume (cellIntersection A N 1) H.val.toSubgroup
    (H.val.toSubgroup.map q.toMonoidHom) : ℂ) = 1
  rw [h, quotientRelativeVolume_self, Complex.ofReal_one]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatCellQuotientVolume_diagonal
#print axioms GlobalTheory.GLp.bruhatCellQuotientVolume_eq_one_of_integral
