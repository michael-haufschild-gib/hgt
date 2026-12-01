import Mathlib.Tactic.Group
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreCovariance
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.OpenKernelCompactNormalizer

/-! The quotient-volume scale of a kernel conjugation is a
multiplicative character of the inducing subgroup. -/

noncomputable section

namespace Representation

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (f : G →* M)

private abbrev volumeFibreGroup := cellIntersection P f.ker 1

theorem quotientRelativeVolume_self (A K : Subgroup G) : quotientRelativeVolume A K K = 1 := by
  rw [quotientRelativeVolume, Subgroup.relativeVolume, Subgroup.relativeVolume]
  simp

def kernelQuotientVolumeCharacter (K : CompactOpenSubgroup f.ker) : P →* ℂ where
  toFun g :=
    quotientRelativeVolume (volumeFibreGroup P f) K.val.toSubgroup
      (conjugateKernelCompactOpen f g.val K).val.toSubgroup
  map_one' := by
    have hz : conjugateKernelCompactOpen f (1 : G) K = K :=
      conjugateKernelCompactOpen_eq_of_mem_normalizer f K (one_mem _)
    change (quotientRelativeVolume _ _ (conjugateKernelCompactOpen f (1 : G) K).val.toSubgroup : ℂ) = 1
    rw [hz, quotientRelativeVolume_self, Complex.ofReal_one]
  map_mul' g h := by
    let a := kernelConjugation f g.val
    let b := kernelConjugation f h.val
    let c := kernelConjugation f (g.val * h.val)
    let L := K.val.toSubgroup
    have hc : c.toMonoidHom = a.toMonoidHom.comp b.toMonoidHom := by
      ext x
      change (g.val * h.val) * x.val * (g.val * h.val)⁻¹ =
        g.val * (h.val * x.val * h.val⁻¹) * g.val⁻¹
      group
    change (quotientRelativeVolume _ L (L.map c.toMonoidHom) : ℂ) = _
    rw [hc, ← Subgroup.map_map]
    have hLo : IsOpen (L.map b.toMonoidHom : Set f.ker) := b.toHomeomorph.isOpenMap _ K.val.isOpen'
    exact (congrArg Complex.ofReal (quotientRelativeVolume_map_scale a
      (map_kernelFibreGroup_conjugation P f g) K.2 K.val.isOpen' hLo)).trans (Complex.ofReal_mul _ _)

end Representation

#print axioms Representation.kernelQuotientVolumeCharacter
