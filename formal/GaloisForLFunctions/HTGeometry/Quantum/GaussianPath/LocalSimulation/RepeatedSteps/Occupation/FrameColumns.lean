import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.ColumnArcs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Frames
import GaloisForLFunctions.HTGeometry.ProjectiveOperatorNormReturnTarget
import GaloisForLFunctions.HTGeometry.SelfAdjointPropagator

/-! # Column readings of an aligned unitary power in a fixed simulator frame -/

open Matrix Filter Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section

variable {J I : Type} [Fintype J] [DecidableEq J]
private abbrev Mat (J : Type) := Matrix J J ℂ

/-- Replacing the eigenvalues of the step while retaining its basis and initial alignment. -/
def frameMatrix (Q B : unitary (Mat J)) (y : UnitAddTorus J) : Mat J :=
  inBasis Q (diagonal fun j => ((y j).toCircle : ℂ)) * B.val

theorem frameMatrix_unitary (Q B : unitary (Mat J)) (y : UnitAddTorus J) :
    frameMatrix Q B y ∈ unitary (Mat J) := by
  apply mul_mem _ B.2
  exact mul_mem (mul_mem Q.2 (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _
    (fun _ => Circle.norm_coe _))) (Q⁻¹).2

private theorem product_distance {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    (A A' B B' : E) (hA : A' ∈ unitary E) (hB : B ∈ unitary E) :
    ‖A*B-A'*B'‖ ≤ ‖A-A'‖+‖B-B'‖ := by
  have h := norm_add_le ((A-A')*B) (A'*(B-B'))
  rw [CStarRing.norm_mul_mem_unitary _ hB,CStarRing.norm_mem_unitary_mul _ hA] at h
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at h

private theorem conjugate_distance {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    (Q Q' B B' : unitary E) (A : E) (hA : A ∈ unitary E) :
    ‖Q.val*A*star Q.val*B.val-Q'.val*A*star Q'.val*B'.val‖ ≤
      2*‖Q.val-Q'.val‖+‖B.val-B'.val‖ := by
  have hstar : star Q.val ∈ unitary E := (Q⁻¹).2
  have hx := product_distance (Q.val*A) (Q'.val*A) (star Q.val) (star Q'.val)
    (mul_mem Q'.2 hA) hstar
  rw [←sub_mul,CStarRing.norm_mul_mem_unitary _ hA,←star_sub,norm_star,←two_mul] at hx
  have hX : Q'.val*A*star Q'.val ∈ unitary E := mul_mem (mul_mem Q'.2 hA) (Q'⁻¹).2
  exact (product_distance _ _ B.val B'.val hX B.2).trans (add_le_add hx le_rfl)

/-- Changing a diagonalizing frame has uniformly small operator cost for every
choice of eigenvalues, including the eigenvalues of arbitrarily high powers. -/
theorem frameMatrix_distance (Q Q' B B' : unitary (Mat J)) (y : UnitAddTorus J) :
    ‖frameMatrix Q B y - frameMatrix Q' B' y‖ ≤ 2 * ‖Q.val-Q'.val‖ + ‖B.val-B'.val‖ :=
  conjugate_distance Q Q' B B' (diagonal fun j => ((y j).toCircle:ℂ))
    (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ fun _ => Circle.norm_coe _)

/-- Unit vectors in the fixed physical frame, read after an arbitrary choice
of the simulator phases. -/
def frameColumns (u : I → EuclideanSpace ℂ J) (Q B : unitary (Mat J))
    (y : UnitAddTorus J) (i : I) : EuclideanSpace ℂ J :=
  (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) (frameMatrix Q B y)) (u i)

theorem norm_frameColumns (u : I → EuclideanSpace ℂ J) (hu : ∀ i, ‖u i‖=1)
    (Q B : unitary (Mat J)) (y : UnitAddTorus J) (i : I) :
    ‖frameColumns u Q B y i‖=1 :=
  (norm_apply_of_mem_unitary (Unitary.map_mem (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ))
    (frameMatrix_unitary Q B y)) _).trans (hu i)

theorem continuous_frameColumns (u : I → EuclideanSpace ℂ J) (Q B : unitary (Mat J)) :
    Continuous (frameColumns u Q B) := by
  apply continuous_pi
  intro i
  change Continuous (fun y : UnitAddTorus J => WithLp.toLp 2 ((frameMatrix Q B y) *ᵥ (u i)))
  have hA : Continuous (fun y : UnitAddTorus J => diagonal fun j => ((y j).toCircle : ℂ)) := by
    exact (continuous_pi fun j => continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply j))).matrix_diagonal
  have hM : Continuous (frameMatrix Q B) := ((continuous_const.mul hA).mul continuous_const).mul continuous_const
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp ((continuous_apply j).comp hM)).mul continuous_const)

#print axioms frameMatrix_distance
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
