import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelQuotientVolumeCharacter

/-! The quotient-volume character is independent of the reference
compact open subgroup. It can be computed after embedding the kernel
as a subgroup of the ambient group. -/

noncomputable section

namespace Representation

variable {G H : Type*} [Group G] [Group H]

theorem quotientRelativeVolume_map_injective (f : G →* H) (hf : Function.Injective f)
    (P A B : Subgroup G) :
    quotientRelativeVolume (P.map f) (A.map f) (B.map f) = quotientRelativeVolume P A B := by
  unfold quotientRelativeVolume
  rw [← Subgroup.map_inf _ _ _ hf, ← Subgroup.map_inf _ _ _ hf]
  simp only [Subgroup.relativeVolume, Subgroup.relIndex_map_map_of_injective _ _ hf]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem quotientRelativeVolume_reference_change (e : G ≃ₜ* G)
    (P : Subgroup G) (hP : P.map e.toMonoidHom = P) (A B : CompactOpenSubgroup G) :
    quotientRelativeVolume P A.val.toSubgroup (A.val.toSubgroup.map e.toMonoidHom) =
      quotientRelativeVolume P B.val.toSubgroup (B.val.toSubgroup.map e.toMonoidHom) := by
  let A' := A.val.toSubgroup
  let B' := B.val.toSubgroup
  let C := B'.map e.toMonoidHom
  have hC : IsOpen (C : Set G) := e.toHomeomorph.isOpenMap _ B.val.isOpen'
  have h₁ := quotientRelativeVolume_map_scale e hP A.2 A.val.isOpen' B.val.isOpen'
  have h₂ := quotientRelativeVolume_mul_of_compact_open P A' B' C A.2 A.val.isOpen' B.2 B.val.isOpen' hC
  have h := h₁.symm.trans h₂.symm
  have hn : quotientRelativeVolume P A' B' ≠ 0 := (quotientRelativeVolume_pos P A' B'
    (Subgroup.relIndex_ne_zero_of_compact_open B.2 A.val.isOpen')
    (Subgroup.relIndex_ne_zero_of_compact_open A.2 B.val.isOpen')).ne'
  change quotientRelativeVolume P A' (A'.map e.toMonoidHom) =
    quotientRelativeVolume P B' C
  apply mul_right_cancel₀ hn
  exact h.trans (mul_comm _ _)

theorem kernelQuotientVolumeCharacter_eq_of_reference {M : Type*} [Group M]
    (P : Subgroup G) (f : G →* M) (A B : CompactOpenSubgroup f.ker) :
    kernelQuotientVolumeCharacter P f A = kernelQuotientVolumeCharacter P f B := by
  ext p
  exact congrArg Complex.ofReal (quotientRelativeVolume_reference_change (kernelConjugation f p.val)
    (cellIntersection P f.ker 1) (map_kernelFibreGroup_conjugation P f p) A B)

end Representation

#print axioms Representation.kernelQuotientVolumeCharacter_eq_of_reference
