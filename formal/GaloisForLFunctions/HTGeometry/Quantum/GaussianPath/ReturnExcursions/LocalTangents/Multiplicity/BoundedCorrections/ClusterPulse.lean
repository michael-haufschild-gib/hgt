import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.EnergyFrame
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.WeightedSweep
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.SpectralCluster
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints

/-! # A physical circuit rotation with explicit gain on a spectral cluster -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ
local instance pulseRegisterAlgebra (N : ℕ) : CStarAlgebra (Reg N) where

private theorem sweep_from_identity {N d : ℕ} (hN : 2≤N) (w : Fin d → Fin N → Option (Fin 3))
    (a : Fin d → ℝ) (t : ℝ) :
    let B := ∑ i, a i • finitePauliSelfAdjoint (w i)
    ∃ (C : TwoQubitCircuit N), C.gateCount≤d*(2*N+1) ∧ ∃ (z : ℂ) (hz : ‖z‖=1),
      ‖1+(t:ℂ) • (Complex.I • B.val)-(phased C z hz).val‖≤(∑ i, |a i|)^2*t^2/2 := by
  intro B
  obtain ⟨C,hC,z,hz,he⟩ := sparse_sweep_bound hN w a (TwoQubitCircuit.one N) (v:=1) norm_one t
  refine ⟨C,by simpa only [Nat.zero_add] using (show C.gateCount≤0+d*(2*N+1) from hC),z,hz,?_⟩
  change ‖(1:ℂ) • (1:Reg N)+(t:ℂ) • ((Complex.I • B.val)*((1:ℂ) • (1:Reg N)))-z • C.eval.val‖≤_ at he
  simpa only [phased,one_smul,mul_one] using he

/-- A diagonal correction on r near-extremal eigenphases costs at most
(r²+1)(2N+1) physical gates. The spectator real-part margin and the
chosen common slope determine the achieved squared-error reduction. -/
theorem cluster_pulse {N : ℕ} (hN : 2≤N) (V : unitary (Reg N)) (u : Bits N → ℂ)
    (hu : diagonal u∈unitary (Reg N)) (J : Finset (Bits N)) (f : Bits N → ℝ)
    (ε γ b : ℝ) (hγ : 0≤γ) (hγ' : γ≤2) (hb : 0≤b) (hb' : b≤4)
    (hf : (4:ℝ)^N*‖f‖^2≤1) (hy : ∀ j, 1-ε^2/2≤(u j).re)
    (hg : ∀ j∉J, 1-ε^2/2+γ≤(u j).re) (hs : ∀ j∈J, (u j).im*f j=b) :
    HasProjectiveCircuitApproximation N (Real.sqrt (ε^2-(γ*b/64)*b))
      ((J.card^2+1)*(2*N+1)) (V.val*diagonal u*star V.val) := by
  obtain ⟨d,hd,w,a,hm,hcomp⟩ := sparse_frame_diagonal V J f
  let B := ∑ i, a i • finitePauliSelfAdjoint (w i)
  let φ := Unitary.conjStarAlgAut ℂ (Reg N) V
  let A := φ.symm B.val
  let t := γ*b/64
  have hmass : (∑ i, |a i|)^2≤1 := hm.trans hf
  have hB : ‖B.val‖≤2 := by
    have he : B.val=∑ i, (a i:ℂ) • finitePauliMatrix (w i) :=
      map_sum (selfAdjoint.submodule ℝ (Reg N)).subtype _ _
    rw [he]
    apply (norm_sum_le _ _).trans
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_finitePauliMatrix,mul_one]
    nlinarith only [hmass,sq_nonneg ((∑ i, |a i|)-1)]
  have hn (M : Reg N) : ‖φ.symm M‖=‖M‖ := NonUnitalStarAlgHom.norm_map φ.symm φ.symm.injective M
  have hA : ‖A‖≤2 := (hn B.val).le.trans hB
  obtain ⟨C,hC,z,hz,he⟩ := sweep_from_identity hN w a t
  let Q := phased C z hz
  let U : unitary (Reg N) := ⟨φ.symm Q.val,Unitary.map_mem φ.symm Q.property⟩
  change ‖1+(t:ℂ) • (Complex.I • B.val)-Q.val‖≤(∑ i, |a i|)^2*t^2/2 at he
  have hrem : ‖U.val-1-(t:ℂ) • (Complex.I • A)‖≤2*t^2 := by
    have hx : U.val-1-(t:ℂ) • (Complex.I • A)=φ.symm (Q.val-(1+(t:ℂ) • (Complex.I • B.val))) := by
      simp only [U,A,map_sub,map_one,map_smul,sub_add_eq_sub_sub]
    rw [hx,hn,norm_sub_rev]
    exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_right hmass (sq_nonneg t),sq_nonneg t])
  have h := cluster_operator_gain u U hu J A f ε γ b hγ hγ' hb hb' hA hy hg hcomp hs hrem
  refine ⟨z,hz,C,?_,?_⟩
  · exact hC.trans (Nat.mul_le_mul_right _ hd)
  · change ‖φ (diagonal u)-Q.val‖≤_
    rw [←hn,map_sub,StarAlgEquiv.symm_apply_apply]
    exact h

#print axioms cluster_pulse
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
