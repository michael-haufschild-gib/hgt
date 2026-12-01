import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Rotation
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralTorusContinuousCircuitHardnessLaw

/-! # Correlating shortest-distance circuit representatives on a finite phase group -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K : ℕ} {X : Type*} [Fintype X] [AddGroup X]

private theorem nearest (D : unitary (Reg K)) (s : ℕ) :
    ∃ A : unitary (Reg K), A.val∈phaseCircuitMatrixImageAtMost K s ∧
      ‖D.val-A.val‖=Metric.infDist D.val (phaseCircuitMatrixImageAtMost K s) := by
  obtain ⟨B,hB,hd⟩ := (isCompact_phaseCircuitMatrixImageAtMost K s).exists_infDist_eq_dist
    (phaseCircuitMatrixImageAtMost_nonempty K s) D.val
  have hU : B∈unitary (Reg K) := by
    obtain ⟨z,hz,C,_,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hB
    have h₁ : star z*z=1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
    have h₂ : z*star z=1 := (mul_comm ..).trans h₁
    obtain ⟨hl,hr⟩ := Unitary.mem_iff.mp C.eval.2
    apply Unitary.mem_iff.mpr
    simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h₁,h₂,hl,hr,one_smul,and_self]
  exact ⟨⟨B,hU⟩,hB,by simpa only [dist_eq_norm] using hd.symm⟩

/-- One choice of physical circuits, each minimizing the operator distance
on its grid point, works for every displacement in the phase group. -/
theorem finite_phase_correlations (D Q : X → unitary (Reg K))
    (hD : ∀ z x, D (z+x)=Q z*D x) (s : ℕ) :
    let d (x) := Metric.infDist (D x).val (phaseCircuitMatrixImageAtMost K s)
    ∃ A : X → unitary (Reg K), (∀ x, (A x).val∈phaseCircuitMatrixImageAtMost K s ∧
      ‖(D x).val-(A x).val‖=d x) ∧
      let T := matrixMean (fun x => (A x).val*star (D x).val)
      ∀ z, let F := matrixMean (fun x => (A (z+x)).val*star (A x).val)
        ‖F-(Q z).val-(T*(Q z).val-(Q z).val*T)‖≤2*((Fintype.card X:ℝ)⁻¹*∑ x, d x^2) := by
  intro d
  choose A hA hdist using fun x => nearest (D x) s
  refine ⟨A,fun x => ⟨hA x,hdist x⟩,?_⟩
  intro T z F
  let R (x : X) := A x*(D x)⁻¹
  have hh := rotation_remainder R (Equiv.addLeft z) (Q z)
  have hprod (x : X) : R (z+x)*Q z*(R x)⁻¹=A (z+x)*(A x)⁻¹ := by
    dsimp only [R]
    rw [hD]
    group
  have hr (x : X) : ‖(R x).val-1‖=d x := by
    change ‖(A x).val*star (D x).val-1‖=_
    rw [←(Unitary.mem_iff.mp (D x).2).2,←sub_mul]
    change ‖((A x).val-(D x).val)*((D x)⁻¹).val‖=_
    rw [CStarRing.norm_mul_mem_unitary _ ((D x)⁻¹).2,norm_sub_rev,hdist]
  change ‖matrixMean (fun x => (R (z+x)*Q z*(R x)⁻¹).val)-(Q z).val-
    (T*(Q z).val-(Q z).val*T)‖≤2*((Fintype.card X:ℝ)⁻¹*∑ x, ‖(R x).val-1‖^2) at hh
  simp_rw [hprod,hr] at hh
  exact hh

#print axioms finite_phase_correlations
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
