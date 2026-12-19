import GaloisForLFunctions.HTGeometry.Distinctions.LocalityOfTheLeastSolution

/-!
# Pointwise solution of simultaneous regional constraints

The free region in an intersection is the meet of the
individual free regions. The least observation adds just
the alternatives already compulsory in some prescription.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

variable {I : Type*} {f : I → Loss B} {g : I → B}

theorem lower_inf (u : Loss B) (g : I → B) :
    u.must (⨅ i, g i) = ⨅ i, u.must (g i) := by
  refine le_antisymm (le_iInf fun i => u.lower_mono (iInf_le g i)) ?_
  rw [← u.adjoint]
  exact le_iInf fun i => (u.adjoint _ _).mpr (iInf_le _ i)

theorem common_interior (t : ∀ i, distance (f i) w ≤ g i) :
    w.must (⨅ i, g i) = ⨅ i, (f i).must (g i) := by
  rw [lower_inf]
  exact congrArg iInf (funext fun i => (inner (t i)).symm)

def compulsory (u : Loss B) (r x : B) := u.may x ⊓ (u.must r)ᶜ

theorem common_report (t : ∀ i, distance (f i) w ≤ g i) (x : B) :
    (least w (⨅ i, g i)).may x = x ⊔ ⨆ i, compulsory (f i) (g i) x := by
  rw [least_report,common_interior t,compl_iInf,inf_iSup_eq]
  exact congrArg (x ⊔ ·) (congrArg iSup
    (funext fun i => (agree.mp (tighten.mpr (t i)) x).symm))

theorem common_region (t : ∀ i, distance (f i) w ≤ g i) :
    (∀ i, distance (f i) u ≤ g i) ↔
    distance w u ≤ ⨅ i, (f i).must (g i) := by
  rw [intersection_ball t,← common_interior t,tighten]

#print axioms lower_inf
#print axioms common_interior
#print axioms common_report
#print axioms common_region

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
