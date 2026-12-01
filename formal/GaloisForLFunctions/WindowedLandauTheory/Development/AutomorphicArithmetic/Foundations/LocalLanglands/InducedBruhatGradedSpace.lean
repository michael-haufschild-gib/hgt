import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InducedCellCompactSupport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InducedCellExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionSupport

/-! Restriction from an open union of cells has compactly supported
image on its closed cell. The preceding support piece is its kernel. -/

noncomputable section

open Set DoubleCoset Topology

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [AddCommGroup W] [Module ℂ W] (P Q : Subgroup G) (x : G)
    (ρ : Representation ℂ P W)

theorem smoothInductionCellRestriction_image_eq_compact
    (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    (hbase : ∀ S ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ (K : Set G) ⊆ S)
    (hρ : ∀ v : W, IsOpen {p : P | ρ p v = v})
    {Y : Set G} (hY : IsOpen Y)
    (hcell : closure (doubleCoset x (P : Set G) Q) ∩ Y = doubleCoset x (P : Set G) Q)
    (hPY : ∀ (p : P) (g : G), g ∈ Y → p.val * g ∈ Y)
    {C : Set G} (hC : IsCompact C) (hcover : ∀ g : G, ∃ p : P, ∃ c ∈ C, g = p.val * c) :
    (smoothInductionSupported P.subtype ρ Y).map (smoothInductionCellRestriction P Q x ρ) =
      compactInductionSupport (cellIntersection P Q x) (ρ.comp (cellIntersectionToLeft P Q x)) := by
  let X := doubleCoset x (P : Set G) Q
  have hX : IsLocallyClosed X :=
    ⟨Y, closure X, hY, isClosed_closure, hcell.symm.trans (Set.inter_comm _ _)⟩
  have hXY : X ⊆ Y := by
    intro g hg
    change g ∈ doubleCoset x (P : Set G) Q at hg
    rw [← hcell] at hg
    exact hg.2
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact exists_compact_cellRestriction_representatives hP hQ hY hcell hC hcover u hu
  · intro u hu
    obtain ⟨D, hD, hd⟩ := hu
    obtain ⟨v, hv, he⟩ :=
      exists_smoothInduction_cell_extension (ρ := ρ) hP hQ hX hbase hρ hY hXY hPY u hD hd
    exact ⟨v, hv, he⟩

end Representation

#print axioms Representation.smoothInductionCellRestriction_image_eq_compact
