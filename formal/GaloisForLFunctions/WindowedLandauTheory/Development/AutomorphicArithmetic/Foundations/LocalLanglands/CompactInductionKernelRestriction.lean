import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionSupport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionCellRestriction

/-! Restriction of a compactly induced function to the kernel of a
split projection has compact support modulo the inducing intersection.
A continuous Levi section removes the projected part of each compact
representative. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V)
    (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)

private def removeSectionPart (g : G) : f.ker :=
  ⟨(s (f g))⁻¹ * g, by
    change f ((s (f g))⁻¹ * g) = 1
    rw [map_mul, map_inv, hs, inv_mul_cancel]⟩

private theorem continuous_removeSectionPart (hf : Continuous f) (hs' : Continuous s) :
    Continuous (removeSectionPart f s hs) :=
  ((hs'.comp hf).inv.mul continuous_id).subtype_mk _

include hs in
theorem smoothInductionCellRestriction_mem_compact_of_split
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hs' : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (u : (coind P.subtype ρ).smoothVectors) (hu : u ∈ compactInductionSupport P ρ) :
    smoothInductionCellRestriction P f.ker 1 ρ u ∈
      compactInductionSupport (cellIntersection P f.ker 1) (ρ.comp (cellIntersectionToLeft P f.ker 1)) := by
  obtain ⟨D, hD, hsup⟩ := hu
  let E : Set G := D ∩ (fun g => s (f g)) ⁻¹' (P : Set G)
  have hE : IsCompact E := hD.inter_right (hP.preimage (hs'.comp hf))
  refine ⟨removeSectionPart f s hs '' E, hE.image (continuous_removeSectionPart f s hs hf hs'), ?_⟩
  intro n hn
  have hval : u.val.val n.val ≠ 0 := by
    simpa only [smoothInductionCellRestriction_apply, one_mul] using hn
  obtain ⟨p, d, hd, he⟩ := hsup _ hval
  have hmul : f p.val * f d = 1 := by
    rw [← map_mul, ← he]
    exact n.2
  have hdP : s (f d) ∈ P := by
    rw [← inv_eq_of_mul_eq_one_right hmul, map_inv]
    exact P.inv_mem (hPsec p)
  have hp : p.val * s (f d) ∈ f.ker := by
    change f (p.val * s (f d)) = 1
    rw [map_mul, hs]
    exact hmul
  let a : cellIntersection P f.ker 1 :=
    ⟨⟨p.val * s (f d), hp⟩, by
      change (1 : G) * (p.val * s (f d)) * 1⁻¹ ∈ P
      simpa only [one_mul, inv_one, mul_one] using P.mul_mem p.2 hdP⟩
  refine ⟨a, removeSectionPart f s hs d, ⟨d, ⟨hd, hdP⟩, rfl⟩, Subtype.ext ?_⟩
  change n.val = (p.val * s (f d)) * ((s (f d))⁻¹ * d)
  rw [mul_assoc, mul_inv_cancel_left, ← he]

end Representation

#print axioms Representation.smoothInductionCellRestriction_mem_compact_of_split
