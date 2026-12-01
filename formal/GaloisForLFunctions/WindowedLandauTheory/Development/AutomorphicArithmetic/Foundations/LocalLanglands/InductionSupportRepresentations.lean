import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InducedBruhatGradedSpace

/-! Support filtrations and compact induction carry the right
translation action. Cell restriction is a surjective intertwiner
onto the compactly induced representation. -/

noncomputable section

open Set DoubleCoset

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (P Q : Subgroup G) (ρ : Representation ℂ P W)

def compactInductionSubrepresentation : Subrepresentation (smoothInduction P.subtype ρ) :=
  ⟨compactInductionSupport P ρ, fun g => compactInductionSupport_le_comap P ρ g⟩

abbrev compactInduction := (compactInductionSubrepresentation P ρ).toRepresentation

def supportedInduction (S : Set G) (hS : ∀ g ∈ S, ∀ q : Q, g * q.val ∈ S) :
    Subrepresentation ((smoothInduction P.subtype ρ).comp Q.subtype) :=
  ⟨smoothInductionSupported P.subtype ρ S, fun q => smoothInductionSupported_le_comap P.subtype ρ Q hS q⟩

variable (x : G) {S : Set G} (hS : ∀ g ∈ S, ∀ q : Q, g * q.val ∈ S)

private abbrev cellSubgroup := cellIntersection P Q x
private abbrev cellCoefficient := ρ.comp (cellIntersectionToLeft P Q x)

private abbrev cellRepresentation := compactInduction (cellSubgroup P Q x) (cellCoefficient P Q ρ x)

def restrictInductionToCell
    (hImage : (smoothInductionSupported P.subtype ρ S).map (smoothInductionCellRestriction P Q x ρ) =
      compactInductionSupport (cellSubgroup P Q x) (cellCoefficient P Q ρ x)) :
    (supportedInduction P Q ρ S hS).toRepresentation.IntertwiningMap (cellRepresentation P Q ρ x) where
  toLinearMap := ((smoothInductionCellRestriction P Q x ρ).domRestrict
    (smoothInductionSupported P.subtype ρ S)).codRestrict _ (fun u => by
      change smoothInductionCellRestriction P Q x ρ u.val ∈
        compactInductionSupport (cellSubgroup P Q x) (cellCoefficient P Q ρ x)
      rw [← hImage]
      exact ⟨u.val, u.2, rfl⟩)
  isIntertwining' q := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext r
    change u.val.val.val ((x * r.val) * q.val) = u.val.val.val (x * (r.val * q.val))
    rw [mul_assoc]

theorem restrictInductionToCell_surjective
    (hImage : (smoothInductionSupported P.subtype ρ S).map (smoothInductionCellRestriction P Q x ρ) =
      compactInductionSupport (cellSubgroup P Q x) (cellCoefficient P Q ρ x)) :
    Function.Surjective (restrictInductionToCell P Q ρ x hS hImage) := by
  intro u
  have hu := u.2
  change u.val ∈ compactInductionSupport (cellSubgroup P Q x) (cellCoefficient P Q ρ x) at hu
  rw [← hImage] at hu
  obtain ⟨v, hv, he⟩ := hu
  exact ⟨⟨v, hv⟩, Subtype.ext he⟩

theorem restrictInductionToCell_eq_zero_iff
    (hImage : (smoothInductionSupported P.subtype ρ S).map (smoothInductionCellRestriction P Q x ρ) =
      compactInductionSupport (cellSubgroup P Q x) (cellCoefficient P Q ρ x))
    (u : (supportedInduction P Q ρ S hS).toSubmodule) {S₀ : Set G}
    (hUnion : S = S₀ ∪ doubleCoset x (P : Set G) Q)
    (hDisj : Disjoint S₀ (doubleCoset x (P : Set G) Q)) :
    restrictInductionToCell P Q ρ x hS hImage u = 0 ↔ u.val ∈ smoothInductionSupported P.subtype ρ S₀ := by
  rw [Subtype.ext_iff]
  change smoothInductionCellRestriction P Q x ρ u.val = 0 ↔ _
  rw [← smoothInductionCellRestriction_ker_inf P Q x ρ hDisj, Submodule.mem_inf, LinearMap.mem_ker]
  exact ⟨fun h => ⟨h, hUnion ▸ u.2⟩, And.left⟩

end Representation

#print axioms Representation.restrictInductionToCell_surjective
#print axioms Representation.restrictInductionToCell_eq_zero_iff
