import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.FiberMeasure
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.GateNet

/-! # Fixed-error circuit capture of a single observable at the full gate budget -/
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d→UnitAddCircle

private theorem conjugate_distance {n : ℕ} (U V : unitary (Reg n)) (A : Reg n) (hA : A∈unitary (Reg n)) :
    ‖inBasis U A-inBasis V A‖≤2*‖U.val-V.val‖ := by
  have he : inBasis U A-inBasis V A=(U.val-V.val)*A*star U.val+V.val*A*star (U.val-V.val) := by
    simp only [inBasis,sub_mul,star_sub,mul_sub]; abel
  rw [he]
  have hU : star U.val∈unitary (Reg n) := (U⁻¹).2
  have hR : ‖V.val*A*star (U.val-V.val)‖=‖U.val-V.val‖ := by
    rw [CStarRing.norm_mem_unitary_mul _ (mul_mem V.2 hA),norm_star]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = _ := by rw [CStarRing.norm_mul_mem_unitary _ hU,CStarRing.norm_mul_mem_unitary _ hA,hR,two_mul]

/-- The fixed-error readouts of every circuit at the near-Hilbert
budget lie in one closed phase set. Its exponentially small relative
mass survives conditioning on any measurable full-date event. -/
theorem spin_capture {n d : ℕ} (hn : 64≤n) (e : (Fin n→Bool)≃Fin (d+1))
    (V : unitary (Reg n)) (A : Reg n) (hA : A.IsHermitian) (hu : A∈unitary (Reg n))
    (hd : ∀ i, ‖A i i‖≤1/20) :
    let P := nearHilbertContinuousCircuitBudget n
    ∃ K : Set (Tor d), IsClosed K ∧
      (∀ θ (C : TwoQubitCircuit n), C.gateCount≤P → ‖spinOrbit e V A θ-inBasis C.eval (inBasis V A)‖≤1/5 → θ∈K) ∧
      ∀ F : Set (Tor d), MeasurableSet F →
        (2:ℝ)^(31*P)*volume.real (K ∩ doubleSpectralPhase ⁻¹' F)≤volume.real F := by
  classical
  intro P
  obtain ⟨N,hcov,hsize⟩ := spin_net hn (s:=P) le_rfl (1/4) (by norm_num)
  let T (W : N) := {θ | ‖spinOrbit e V A θ-inBasis W.val (inBasis V A)‖≤(7/10:ℝ)}
  refine ⟨⋃ W, T W,isClosed_iUnion_of_finite (fun _ =>
    isClosed_le ((continuous_spinOrbit e V A).sub continuous_const).norm continuous_const),?_,?_⟩
  · intro θ C hs hfit
    obtain ⟨W,hW,hw⟩ := hcov C hs
    refine mem_iUnion.mpr ⟨⟨W,hW⟩,?_⟩
    have hB : inBasis V A∈unitary (Reg n) := mul_mem (mul_mem V.2 hu) (V⁻¹).2
    have hmove := conjugate_distance C.eval W _ hB
    change ‖spinOrbit e V A θ-inBasis W (inBasis V A)‖≤7/10
    linarith only [hfit,hmove,hw,norm_sub_le_norm_sub_add_norm_sub
      (spinOrbit e V A θ) (inBasis C.eval (inBasis V A)) (inBasis W (inBasis V A))]
  · intro F hF
    have hd' : 2^n=d+1 := by simpa using Fintype.card_congr e
    let M := (2:ℝ)^((d+1)/2)
    have hcap (W : N) : M*volume.real (T W ∩ doubleSpectralPhase ⁻¹' F)≤volume.real F :=
      conditional_spin_tube e V A hA hu (1/20) (7/10) hd (by norm_num) _ F hF
    have hp : (2:ℝ)^(31*P)*(N.card:ℝ)≤M := calc
      _ ≤ (2:ℝ)^(31*P)*2^(n+32*n*P) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ ≤ M := by rw [←pow_add,add_comm]; exact pow_le_pow_right₀ (by norm_num) (hd' ▸ spin_net_saving hn)
    rw [iUnion_inter]
    have hsum : M*volume.real (⋃ W, T W ∩ doubleSpectralPhase ⁻¹' F)≤N.card*volume.real F := calc
      _ ≤ M*∑ W, volume.real (T W ∩ doubleSpectralPhase ⁻¹' F) := mul_le_mul_of_nonneg_left
        (measureReal_iUnion_fintype_le _) (by dsimp only [M]; positivity)
      _ = _ := Finset.mul_sum ..
      _ ≤ ∑ _W : N, volume.real F := Finset.sum_le_sum fun W _ => hcap W
      _ = _ := by simp
    apply le_of_mul_le_mul_left (a:=M) _ (by dsimp only [M]; positivity)
    calc
      _ = (2:ℝ)^(31*P)*(M*volume.real (⋃ W, T W ∩ doubleSpectralPhase ⁻¹' F)) := mul_left_comm ..
      _ ≤ (2:ℝ)^(31*P)*(N.card*volume.real F) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hp measureReal_nonneg

#print axioms spin_capture
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
