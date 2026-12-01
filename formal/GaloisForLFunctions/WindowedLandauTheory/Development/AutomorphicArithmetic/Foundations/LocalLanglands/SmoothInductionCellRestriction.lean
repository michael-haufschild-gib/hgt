import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionSupport
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-! Restricting an induced function to a double coset gives a function
on the right parabolic, equivariant under its conjugated intersection
with the inducing subgroup. On a successive support piece the kernel
is the preceding support piece. -/

noncomputable section

open Set DoubleCoset

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (P Q : Subgroup G) (x : G)
    (ρ : Representation ℂ P W)

/-- Subgroup of the right factor acting on the base point through the left factor. -/
def cellIntersection : Subgroup Q :=
  (P.comap (MulAut.conj x).toMonoidHom).subgroupOf Q

def cellIntersectionToLeft : cellIntersection P Q x →* P where
  toFun h := ⟨x * h.val.val * x⁻¹, h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' h k := Subtype.ext (by
    change x * (h.val.val * k.val.val) * x⁻¹ =
      x * h.val.val * x⁻¹ * (x * k.val.val * x⁻¹)
    group)

theorem smoothInductionCellRestriction_equivariant (u : (coind P.subtype ρ).smoothVectors)
    (h : cellIntersection P Q x) (q : Q) :
    u.val.val (x * (h.val * q).val) =
      ρ (cellIntersectionToLeft P Q x h) (u.val.val (x * q.val)) := by
  rw [← smoothInduction_equivariance P.subtype ρ u]
  apply congrArg u.val.val
  change x * (h.val.val * q.val) = x * h.val.val * x⁻¹ * (x * q.val)
  group

/-- Restriction along the orbit of the right subgroup through the chosen representative. -/
def smoothInductionCellRestriction :
    (coind P.subtype ρ).smoothVectors →ₗ[ℂ]
      (coind (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x))).smoothVectors where
  toFun u := by
    let τ := coind (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x))
    let z : coindV (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x)) :=
      ⟨fun q => u.val.val (x * q.val), smoothInductionCellRestriction_equivariant P Q x ρ u⟩
    refine ⟨z, (τ.mem_smoothVectors z).mpr (τ.isOpen_vectorStabilizer_of_open_subgroup
      (H := ((coind P.subtype ρ).vectorStabilizer u.val).subgroupOf Q) ?_ ?_)⟩
    · exact (((coind P.subtype ρ).mem_smoothVectors u.val).mp u.2).preimage continuous_subtype_val
    · intro q hq
      apply Subtype.ext
      funext r
      have he := congrArg (fun f : coindV P.subtype ρ => f.val (x * r.val)) hq
      change u.val.val ((x * r.val) * q.val) = u.val.val (x * r.val) at he
      change u.val.val (x * (r.val * q.val)) = u.val.val (x * r.val)
      simpa only [mul_assoc] using he
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl

@[simp]
theorem smoothInductionCellRestriction_apply (u : (coind P.subtype ρ).smoothVectors) (q : Q) :
    (smoothInductionCellRestriction P Q x ρ u).val.val q = u.val.val (x * q.val) :=
  rfl

theorem smoothInductionCellRestriction_eq_zero_iff (u : (coind P.subtype ρ).smoothVectors) :
    smoothInductionCellRestriction P Q x ρ u = 0 ↔
      ∀ g ∈ doubleCoset x (P : Set G) Q, u.val.val g = 0 := by
  constructor
  · intro hu g hg
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_doubleCoset.1 hg
    have hz := congrArg (fun f => f.val.val (⟨q, hq⟩ : Q)) hu
    change u.val.val (x * q) = 0 at hz
    rw [mul_assoc]
    change u.val.val (P.subtype ⟨p, hp⟩ * (x * q)) = 0
    rw [smoothInduction_equivariance P.subtype ρ, hz, map_zero]
  · intro hu
    apply Subtype.ext
    apply Subtype.ext
    funext q
    exact hu _ (mem_doubleCoset.2 ⟨1, P.one_mem, q, q.2, by rw [one_mul]⟩)

theorem smoothInductionCellRestriction_ker_inf {S : Set G}
    (hS : Disjoint S (doubleCoset x (P : Set G) Q)) :
    (smoothInductionCellRestriction P Q x ρ).ker ⊓
        smoothInductionSupported P.subtype ρ (S ∪ doubleCoset x (P : Set G) Q) =
      smoothInductionSupported P.subtype ρ S := by
  ext u
  rw [Submodule.mem_inf, LinearMap.mem_ker, smoothInductionCellRestriction_eq_zero_iff]
  constructor
  · rintro ⟨hcell, hsupport⟩ g hg
    by_cases hc : g ∈ doubleCoset x (P : Set G) Q
    · exact hcell g hc
    · exact hsupport g (fun h => h.elim hg hc)
  · intro hu
    exact ⟨fun g hg => hu g (fun hs => Set.disjoint_left.1 hS hs hg),
      smoothInductionSupported_mono P.subtype ρ subset_union_left hu⟩

end Representation

#print axioms Representation.smoothInductionCellRestriction_ker_inf
