import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.SeparatedLevels
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Recovering the physical phase target by dephasing a mean of affordable circuits -/

open Set Matrix Metric MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev Bits (K : ℕ) := Fin K → Bool
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem back (V : unitary (Mat I)) (X : Mat I) : inBasis V⁻¹ (inBasis V X)=X := by
  change star V.val*(V.val*X*star V.val)*star (star V.val)=X
  simp only [star_star,mul_assoc,←mul_assoc (star V.val) V.val,(Unitary.mem_iff.mp V.2).1,
    one_mul,mul_one]

private theorem diagonal_error (p : I → ℂ) (A Y : Mat I) :
    ‖diagonal p-diagonal (fun i => Y i i)‖≤‖diagonal p+(A*diagonal p-diagonal p*A)-Y‖ := by
  rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := norm_entry_le_l2_opNorm (diagonal p+(A*diagonal p-diagonal p*A)-Y) i i
  simpa only [Pi.sub_apply,Matrix.sub_apply,Matrix.add_apply,diagonal_apply_eq,mul_diagonal,diagonal_mul,
    mul_comm (A i i) (p i),sub_self,add_zero] using h

/-- Symmetric time averaging in the specified laboratory energy basis. -/
def laboratoryWindow (V : unitary (Mat I)) (d : I → ℝ) (T : ℝ) (Y : Mat I) :=
  inBasis V (window d T (inBasis V⁻¹ Y))

private theorem hull_contractive {K s : ℕ} {Y : Mat (Bits K)}
    (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s)) : ‖Y‖≤1 := by
  have hsub : phaseCircuitMatrixImageAtMost K s ⊆ closedBall (0:Mat (Bits K)) 1 := by
    intro X hX
    obtain ⟨z,hz,C,_,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX
    simp only [mem_closedBall,dist_zero_right,norm_smul,hz,CStarRing.norm_coe_unitary,mul_one,le_rfl]
  simpa only [mem_closedBall,dist_zero_right] using convexHull_min hsub (convex_closedBall _ _) hY

/-- Every phase in the original energy basis is recovered to quadratic
mean error plus the inverse gap-time product. The input to time averaging
is a convex combination of physical circuits using at most twice the budget. -/
theorem calibrated_phase_mean {K d : ℕ} (e : Bits K ≃ Fin (d+1))
    (V : unitary (Mat (Bits K))) (E : Bits K → ℝ) {g T : ℝ} (hg : 0<g) (hT : 0<T)
    (hsep : ∀ i j, i≠j → g≤|E i-E j|) (s : ℕ) (z : Fin d → UnitAddCircle) :
    let D := projectiveSpectralMatrix e V
    let μ := ∫ y, (infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2
    ∀ δ> (0:ℝ), ∃ Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)),
      ‖D z-laboratoryWindow V E T Y‖<2*μ+δ+T⁻¹*(Real.sqrt packConstant/g) := by
  intro D μ δ hδ
  obtain ⟨A,_,hA⟩ := all_phase_correlations e V s
  obtain ⟨Y,hY,he⟩ := (infDist_lt_iff
    ((phaseCircuitMatrixImageAtMost_nonempty K (s+s)).mono (subset_convexHull ℝ _))).mp
    ((hA z).trans_lt (lt_add_of_pos_right _ hδ))
  rw [dist_eq_norm] at he
  let p (i : Bits K) := fourier 1 (RHTower.zeroAnchoredPhase d z (e i))
  let B := inBasis V⁻¹ A
  let Z := inBasis V⁻¹ Y
  have hinv (X : Mat (Bits K)) : inBasis V (inBasis V⁻¹ X)=X := by
    simpa only [inv_inv] using back V⁻¹ X
  have hZ : ‖Z‖≤1 := by
    change ‖(V⁻¹).val*Y*star (V⁻¹).val‖≤1
    rw [l2_opNorm_unitary_conj_eq (V⁻¹).2]
    exact hull_contractive hY
  have hrepr : D z+(A*D z-D z*A)-Y=inBasis V (diagonal p+(B*diagonal p-diagonal p*B)-Z) := by
    have hadd (M N : Mat (Bits K)) : inBasis V (M+N)=inBasis V M+inBasis V N := by
      simp only [inBasis,mul_add,add_mul]
    rw [←inBasis_sub,hadd,←inBasis_sub,←inBasis_mul,←inBasis_mul]
    change D z+(A*D z-D z*A)-Y=
      inBasis V (diagonal p)+(inBasis V (inBasis V⁻¹ A)*inBasis V (diagonal p)-
      inBasis V (diagonal p)*inBasis V (inBasis V⁻¹ A))-inBasis V (inBasis V⁻¹ Y)
    rw [hinv,hinv]
    rfl
  rw [hrepr,inBasis,l2_opNorm_unitary_conj_eq V.2] at he
  have hd := (diagonal_error p B Z).trans_lt he
  have hw := (window_off_diagonal E hT hg hsep Z).trans (mul_le_of_le_one_right (by positivity) hZ)
  refine ⟨Y,hY,?_⟩
  change ‖inBasis V (diagonal p)-inBasis V (window E T Z)‖<_
  rw [inBasis_sub,inBasis,l2_opNorm_unitary_conj_eq V.2]
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (diagonal fun i => Z i i) _).trans_lt (add_lt_add_of_lt_of_le hd hw)

#print axioms calibrated_phase_mean
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
