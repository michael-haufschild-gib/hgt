import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TraceFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.IsolatedFields.GaussianWindow
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.FirstExcess
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products

/-! # Rank needed by short circuits on either side of an actual first return -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ

/-- Apply the spectral tail estimate to the phase-adjusted relative unitary. -/
private theorem relative_trace {n : ℕ} (U : unitary (Reg n)) (C : TwoQubitCircuit n)
    (R : Reg n) {z : ℂ} (hz : ‖z‖=1) {e : ℝ} (he : 0≤e) (he₂ : e≤2)
    (hfit : ‖U.val-z • C.eval.val-R‖≤e) :
    (2:ℝ)^n*(1-e^2/2)-(R.rank:ℝ)*(2-e^2/2) ≤ ‖(C.eval.valᴴ*U.val).trace‖ := by
  let V : unitary (Reg n) := ⟨z • C.eval.val,phase_unitary C.eval.2 hz⟩
  let Q := (-star V.val)*R
  have hq : Q.rank≤R.rank := rank_mul_le_right _ _
  have hid : (1-star V.val*U.val)-Q = -(star V.val*(U.val-V.val-R)) := by
    rw [mul_sub,mul_sub,(Unitary.mem_iff.mp V.2).1]
    simp only [Q,neg_mul]
    abel
  have hn : ‖(1-(V⁻¹*U).val)-Q‖≤e := by
    change ‖(1-star V.val*U.val)-Q‖≤e
    rwa [hid,norm_neg,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)]
  have h := rank_trace (V⁻¹*U) Q he he₂ hn
  have htr : ‖(V⁻¹*U).val.trace‖=‖(C.eval.valᴴ*U.val).trace‖ := by
    change ‖(star (z • C.eval.val)*U.val).trace‖=_
    rw [star_smul,Matrix.smul_mul,Matrix.trace_smul,norm_smul,norm_star,hz,one_mul]
    rfl
  rw [htr,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hq)
    (by linarith only [pow_le_pow_left₀ he he₂ 2])) _).trans h

/-- At the inverse-root time scale an operator fit must discard a macroscopic
fraction of the Hilbert space, uniformly over all phases and cheap circuits. -/
theorem gaussian_rank_startup {e α : ℝ} (he : 0≤e) (he₂ : e≤2)
    (hα : 0<1-e^2/2-α*(2-e^2/2)) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (t : ℝ), A≤(n+2:ℕ)*t^2 → |t|≤1 → ∀ (C : TwoQubitCircuit (n+2)),
      (C.gateCount:ℝ)≤c*(n+2:ℕ) → ∀ z : ℂ, ‖z‖=1 → ∀ R : Reg (n+2),
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • C.eval.val-R‖≤e →
      α*(2:ℝ)^(n+2)<R.rank := by
  obtain ⟨A,c,hA,hc,h⟩ := gaussian_small_gate_overlap hα
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro t ht hb C hC z hz R heR
  let U : unitary (Reg (n+2)) := ⟨_,unitaryEvolution_mem_unitary
    (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)) t⟩
  have hlow := relative_trace U C R hz he he₂ heR
  have hhi := (div_lt_iff₀ (by positivity : 0<(2:ℝ)^(n+2))).mp (hn t ht hb C hC)
  change ‖(C.eval.valᴴ*U.val).trace‖ < _ at hhi
  by_contra! hr
  have hweight : 0≤2-e^2/2 := by linarith only [pow_le_pow_left₀ he he₂ 2]
  nlinarith only [hlow.trans_lt hhi,mul_le_mul_of_nonneg_right hr hweight]

/-- A genuine circuit at the initial date transports a rank-corrected fit
at a second date to their time difference with the same correction rank. -/
private theorem transport {n s : ℕ} (H : selfAdjoint (Reg n)) {v t e f : ℝ}
    (hv : HasProjectiveCircuitApproximation n f s (unitaryEvolution H.val v))
    (C : TwoQubitCircuit n) {z : ℂ} (hz : ‖z‖=1) (R : Reg n)
    (hh : ‖unitaryEvolution H.val (v+t)-z • C.eval.val-R‖≤e) :
    ∃ (B : TwoQubitCircuit n) (w : ℂ) (Q : Reg n), B.gateCount≤C.gateCount+s ∧
      ‖w‖=1 ∧ Q.rank≤R.rank ∧ ‖unitaryEvolution H.val t-w • B.eval.val-Q‖≤e+f := by
  obtain ⟨y,hy,L,hL,hl⟩ := hv.neg_time H
  let U := unitaryEvolution H.val (v+t)
  let V := unitaryEvolution H.val (-v)
  let Z := z • C.eval.val
  let Y := y • L.eval.val
  have hprod : U*V=unitaryEvolution H.val t := by
    simpa only [U,V,sub_neg_eq_add,add_comm t v] using unitaryEvolution_sub_mul H t (-v)
  have hphase : (z*y) • (C.mul L).eval.val=Z*Y := by
    rw [TwoQubitCircuit.mul_eval]
    change _ • (C.eval.val*L.eval.val)=(z • C.eval.val)*(y • L.eval.val)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine ⟨C.mul L,z*y,R*V,by rw [TwoQubitCircuit.mul_gateCount]; omega,
    by rw [norm_mul,hz,hy,one_mul],rank_mul_le_left ..,?_⟩
  rw [←hprod,hphase,show U*V-Z*Y-R*V=(U-Z-R)*V+Z*(V-Y) by noncomm_ring]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rwa [CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary H.2 (-v))]
  · rwa [CStarRing.norm_mem_unitary_mul _ (phase_unitary C.eval.2 hz)]

/-- At each first physical dip after the original crossing, approaching half
the register dimension in freely corrected directions still fails to fit the rebound. -/
theorem gaussian_first_dip_rank {α : ℝ} (hα : α<49/99) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ (s : ℕ) (C : TwoQubitCircuit (n+2)), ((C.gateCount+s:ℕ):ℝ)≤c*(n+2:ℕ) →
      ∀ t : ℝ, A≤(n+2:ℕ)*t^2 → |t|≤1 → ∀ z : ℂ, ‖z‖=1 → ∀ R : Reg (n+2),
        let v := RepeatedGates.PhysicalBlocks.firstLowAfterCrossing ω n s
        ‖unitaryEvolution H.val (v+t)-z • C.eval.val-R‖≤1/10 → α*(2:ℝ)^(n+2)<R.rank := by
  obtain ⟨A,c,hA,hc,h⟩ := gaussian_rank_startup (e:=1/5) (α:=α) (by norm_num) (by norm_num)
    (by linarith only [hα])
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro H s C hC t ht htime z hz R v hf
  have hv : HasProjectiveCircuitApproximation (n+2) (1/10) s (unitaryEvolution H.val v) :=
    (PrecisionReturns.firstVisit_isLeast H _ s (by norm_num : (0:ℝ)<1/10)).1.2
  obtain ⟨B,w,Q,hB,hw,hQ,hfit⟩ := transport H hv C hz R hf
  have hb := ((Nat.cast_le (α:=ℝ)).mpr hB).trans hC
  exact (hn t ht htime B hb w hw Q (by convert hfit using 1; norm_num)).trans_le
    ((Nat.cast_le (α:=ℝ)).mpr hQ)

#print axioms gaussian_rank_startup
#print axioms gaussian_first_dip_rank
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
