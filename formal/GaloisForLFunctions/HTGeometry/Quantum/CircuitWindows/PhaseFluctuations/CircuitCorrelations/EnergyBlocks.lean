import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets

/-! # Simultaneous operator error on all equal-phase energy subspaces -/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type) := Matrix I I ℂ

/-- Projection onto energy levels on which the target takes value c. -/
def phaseProjection (V : unitary (Mat I)) (p : I → ℂ) (c : ℂ) : Mat I :=
  inBasis V (diagonal fun i => if p i=c then (1:ℂ) else 0)

private theorem projection_norm (V : unitary (Mat I)) (p : I → ℂ) (c : ℂ) :
    ‖phaseProjection V p c‖ ≤ 1 := by
  rw [phaseProjection,inBasis,l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split_ifs <;> simp

private theorem projection_eigen (V : unitary (Mat I)) (p : I → ℂ) (c : ℂ) :
    let D := inBasis V (diagonal p)
    let P := phaseProjection V p c
    P*D=c • P ∧ D*P=c • P := by
  intro D P
  let q (i) := if p i=c then (1:ℂ) else 0
  have h (i) : q i*p i=c*q i := by by_cases hi : p i=c <;> simp [q,hi]
  have h' (i) : p i*q i=c*q i := (mul_comm ..).trans (h i)
  change inBasis V (diagonal q)*inBasis V (diagonal p)=c • inBasis V (diagonal q) ∧
    inBasis V (diagonal p)*inBasis V (diagonal q)=c • inBasis V (diagonal q)
  simp only [inBasis_mul,inBasis_smul,diagonal_mul_diagonal,←Matrix.diagonal_smul,h,h',and_self]
  rfl

private theorem compression (V : unitary (Mat I)) (p : I → ℂ) (c : ℂ) (T Y : Mat I) :
    let D := inBasis V (diagonal p)
    let P := phaseProjection V p c
    ‖P*(D-Y)*P‖ ≤ ‖D+(T*D-D*T)-Y‖ := by
  intro D P
  obtain ⟨hPD,hDP⟩ := projection_eigen V p c
  have hz : P*(T*D-D*T)*P=0 := by
    rw [mul_sub,sub_mul,←mul_assoc P T D,mul_assoc (P*T) D P,hDP,
      ←mul_assoc P D T,hPD,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,sub_self]
  have he : P*(D+(T*D-D*T)-Y)*P=P*(D-Y)*P := by
    rw [show D+(T*D-D*T)-Y=(D-Y)+(T*D-D*T) by abel,mul_add,add_mul,hz,add_zero]
  rw [←he]
  have hn := projection_norm V p c
  exact (norm_mul_le ..).trans ((mul_le_mul (norm_mul_le ..) hn (norm_nonneg _) (by positivity)).trans
    (by rw [mul_one]; exact mul_le_of_le_one_left (norm_nonneg _) hn))

/-- One finite mixture of doubled-budget laboratory circuits recovers
every spectral block of any target, including degenerate blocks. The
error approaches twice the Haar mean squared circuit error. -/
theorem all_energy_blocks {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitary (Mat (Fin K → Bool))) (s : ℕ) (z : Fin d → UnitAddCircle) :
    let D := projectiveSpectralMatrix e V
    let p (i) := fourier 1 (RHTower.zeroAnchoredPhase d z (e i))
    let μ := ∫ y, (Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2
    ∀ δ > (0:ℝ), ∃ Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)),
      ∀ c : ℂ, let P := phaseProjection V p c
        ‖P*(D z-Y)*P‖ < 2*μ+δ := by
  intro D p μ δ hδ
  obtain ⟨T,_,hT⟩ := all_phase_correlations e V s
  obtain ⟨Y,hY,hd⟩ := (Metric.infDist_lt_iff
    ((phaseCircuitMatrixImageAtMost_nonempty K (s+s)).mono (subset_convexHull ℝ _))).mp
    ((hT z).trans_lt (lt_add_of_pos_right _ hδ))
  rw [dist_eq_norm] at hd
  exact ⟨Y,hY,fun c => (compression V p c T Y).trans_lt hd⟩

#print axioms all_energy_blocks
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
