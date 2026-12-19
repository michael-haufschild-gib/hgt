import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Clipping
import GaloisForLFunctions.HTGeometry.ConstitutiveClosedAdmissionHull
import GaloisForLFunctions.HTGeometry.ConstitutivePositiveOverlapDefect

/-!
# Closedness decides continuity at the Hausdorff completion

Use the canonical continuous Hausdorff quotient of all stage identifications.
On a compact Hausdorff source it creates no new identifications exactly
when the union of the stage kernels has closed graph.
-/

open scoped Classical
open Filter Topology
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

open _root_.HTGeometry

variable {X Y I : Type*}

/-- The finite specialization is the original fibrewise overlap measurement. -/
theorem finite_defect [Fintype X] [DecidableEq Y] (f : X → Y) (u v : X → ℝ) (y : Y) :
    defect f u v y = finiteOverlapDefect u v f y := by
  have e (w : X → ℝ) : push f w y = finiteSignedFiberMass w f y := by
    rw [push, tsum_fintype, finiteSignedFiberMass]
    apply Finset.sum_congr rfl
    intro x _
    by_cases p : f x = y <;> simp [keep, p]
  rw [defect, e, e, e]
  rfl

theorem finite_total [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (u v : X → ℝ) :
    (∑' y, defect f u v y) = finiteOverlapDefectMass u v f := by
  simp only [tsum_fintype, finite_defect, finiteOverlapDefectMass]

variable [TopologicalSpace X] {F : I → X → Y}

/-- The universal continuous Hausdorff observer forgetting all stage collisions. -/
def completion (F : I → X → Y) : X → AnalyticAdmission (Collides F) :=
  analyticAdmissionMk (Collides F)

theorem completion_refines (F : I → X → Y) (i : I) : Refines (F i) (completion F) :=
  fun _ _ e => analyticAdmissionRel_contains (R := Collides F) ⟨i, e⟩

variable [CompactSpace X] [T2Space X] [Preorder I] [IsDirectedOrder I] [Nonempty I]

theorem realized_iff_closed (h : Coarsening F) :
    Realized F (completion F) ↔ IsClosed (admissionRelationGraph (Collides F)) := by
  constructor
  · intro a
    have e : Collides F = analyticAdmissionRel (Collides F) := by
      funext x y
      exact propext ⟨analyticAdmissionRel_contains, a x y⟩
    rw [e]
    exact isClosed_analyticAdmissionRel (Collides F)
  intro a x y e
  have eq : (⇑(Setoid.ker (classes F))) = Collides F := by
    funext u v
    exact propext (class_eq h u v)
  have closed : IsClosedAdmissionSetoid (Setoid.ker (classes F)) := by
    unfold IsClosedAdmissionSetoid
    rw [eq]
    exact a
  apply (class_eq h x y).mp
  exact analyticAdmissionRel_least_closed_equivalence (R := Collides F)
    (Setoid.ker (classes F)) closed (fun u v p => (class_eq h u v).mpr p) e

/-- Universal convergence in variation holds precisely for a closed union of
the stage equivalences. The inputs may vary subject to atomic tightness and
coordinatewise convergence. -/
theorem completion_iff_closed (h : Coarsening F) :
    (∀ U V u v, Tends atTop U u → Tends atTop V v →
      ContinuousDefect F (completion F) U V u v) ↔
      IsClosed (admissionRelationGraph (Collides F)) :=
  (universal_iff h (completion_refines F)).trans (realized_iff_closed h)

theorem completion_atoms_iff_closed (h : Coarsening F) :
    (∀ x y, ContinuousDefect F (completion F)
      (fun _ => atom x) (fun _ => atom y) (atom x) (atom y)) ↔
      IsClosed (admissionRelationGraph (Collides F)) :=
  (test_atoms h (completion_refines F)).trans (realized_iff_closed h)

open Clipping in
/-- The clipping tower has tight stage defects but jumps by a unit in its
canonical Hausdorff quotient. -/
theorem completion_jump :
    ¬ IsClosed (admissionRelationGraph (Collides clip)) ∧
    UniformlyTight (fun i => defect (clip i) (atom 0) (atom 1)) ∧
    ∀ i, variation (projected (completion clip) (clip i) (atom 0) (atom 1))
      (defect (completion clip) (atom 0) (atom 1)) = 1 := by
  have c : Continuous (completion clip) := continuous_analyticAdmissionMk _
  have p := completion_refines clip
  refine ⟨fun h => ?_, tight_jump.1, jump c p⟩
  exact endpoints_never ((realized_iff_closed tower).mpr h 0 1 (collapse c p 0))

#print axioms finite_defect
#print axioms finite_total
#print axioms completion_iff_closed
#print axioms completion_atoms_iff_closed
#print axioms completion_jump

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic
