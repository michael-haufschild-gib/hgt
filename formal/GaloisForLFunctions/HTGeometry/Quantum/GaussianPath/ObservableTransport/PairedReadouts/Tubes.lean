import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.PairedReadouts.Cut
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.FiberMeasure

/-! # Joint readout tubes retain half the spectral sign bits under conditioning -/
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.PairedReadouts
open SpinPlateau CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d→UnitAddCircle

/-- Any pair of fixed readout targets, at common radius less than one
half, occupies at most 2^(-D/2) of each doubled-phase event. -/
theorem pair_tube {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1)) (V : unitary (Reg n))
    (A B : Reg n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hu : A∈unitary (Reg n)) (hv : B∈unitary (Reg n)) (hanti : A*B= -(B*A))
    (W Q : Reg n) (r : ℝ) (hr : r^2<1/4) (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^((d+1)/2)*volume.real
      (({θ | ‖spinOrbit e V A θ-W‖≤r} ∩ {θ | ‖spinOrbit e V B θ-Q‖≤r}) ∩
        doubleSpectralPhase ⁻¹' F)≤volume.real F := by
  obtain ⟨c,hc⟩ := pair_cut A B hA hB hu hv hanti
  have hclosed (M R : Reg n) : IsClosed {θ | ‖spinOrbit e V M θ-R‖≤r} :=
    isClosed_le ((continuous_spinOrbit e V M).sub continuous_const).norm continuous_const
  apply conditional_cut_target e c _ ((hclosed A W).inter (hclosed B Q)).measurableSet _ F hF
  intro θ x y s hx hy hout
  let bits (x : Fin d→Bool) := Fin.cons false x ∘ e
  let shift (x : Fin d→Bool) := θ+anchoredBooleanProjectivePhase x
  have dist (M R : Reg n) (h₁ : ‖spinOrbit e V M (shift x)-R‖≤r)
      (h₂ : ‖spinOrbit e V M (shift y)-R‖≤r) :
      ‖signConjugate M (bits x)-signConjugate M (bits y)‖≤2*r := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (spinOrbit e V M (shift x)) R (spinOrbit e V M (shift y))
    rw [norm_sub_rev R] at ht
    have hh : ‖spinOrbit e V M (shift x)-spinOrbit e V M (shift y)‖≤2*r := by linarith only [ht,h₁,h₂]
    simpa only [shift,spinOrbit_add_sign,inBasis_sub,inBasis,
      l2_opNorm_unitary_conj_eq (projectiveSpectralUnitary e V θ*V).2] using hh
  funext i
  by_cases hi : c i=s
  · rcases hc i with ha|hb
    · exact recover_column A c s r (bits x) (bits y) i hi (hr.trans_le ha) hout (dist A W hx.1 hy.1)
    · exact recover_column B c s r (bits x) (bits y) i hi (hr.trans_le hb) hout (dist B Q hx.2 hy.2)
  · exact hout i hi

#print axioms pair_tube
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.PairedReadouts
