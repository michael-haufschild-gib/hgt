import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.LocalEvolution
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.FlipSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.Calibration.SmallAngles

/-! # An individually resolved local eigenphase on each guarded triple -/

open Matrix Set Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open OrderedSignals
open private probe_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.RequiredPairs
noncomputable section
variable {n : ℕ}
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- The local replacement has a spectral value whose square is separated
from one by order t². Every such defect is at most linear in t. -/
theorem guarded_spectral_reading {e f : Fin (n+1)} (hm : e.succ=f.castSucc) {i j : Fin (n+2)}
    (hi : i∈tripleSites e f) (hj : j∈tripleSites e f) (hne : i≠j) (u : PathShell n)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    let S := incidentSites (tripleSites e f)
    let d := ‖pathHamiltonian (packetPerturbation e f u)‖
    let E := ∑ l∈S.biUnion pathIncidentLabels, |u l|
    let U := unitaryEvolution (pathHamiltonian u) t
    let P := packetProbe e i
    let Q := packetProbe e j
    4*d*(2*E+d)≤1/256 →
      ∃ X : unitary (Reg (n+2)), IsSiteSupported S X.val ∧ IsSelfAdjoint X.val ∧
        ‖star U*P*U-X.val‖≤t^2/128 ∧
        ∃ z∈spectrum ℂ (X.val*Q), ‖z‖=1 ∧ (15/32)*t^2≤‖z^2-1‖ ∧ ‖z^2-1‖≤8*t := by
  intro S d E U P Q hcal
  obtain ⟨W,hW,hloc⟩ := guarded_local_evolution hm hi u ht.1.le hcal
  obtain ⟨K,_,hsig,hfit,hmove⟩ := guarded_real_reading hm hi hj hne u ht hcal
  let X := star W.val*P*W.val
  let B := packetImage e f i
  have hX : X∈unitary _ := mul_mem (mul_mem (Unitary.star_mem W.2) (finitePauliMatrix_mem_unitary _)) W.2
  have hP : IsSelfAdjoint P := (finitePauliMatrix_isHermitian _).isSelfAdjoint
  have hQ : IsSelfAdjoint Q := (finitePauliMatrix_isHermitian _).isSelfAdjoint
  have hx : IsSelfAdjoint X := by
    change star (star W.val*P*W.val)=_
    simp only [X,star_mul,star_star,hP.star_eq,mul_assoc]
  have hs : IsSiteSupported S P := IsSiteSupported.mono
    ((Finset.singleton_subset_iff.mpr hi).trans (show tripleSites e f⊆S from subset_union_left)) (probe_supported i _)
  refine ⟨⟨X,hX⟩,(hW.conjTranspose.matrix_mul hs).matrix_mul hW,hx,hloc,?_⟩
  obtain ⟨z,hz,hn,he⟩ := spectral_involution_defect (mul_mem hX (finitePauliMatrix_mem_unitary _ : Q∈unitary _))
  change ‖z^2-1‖=‖X*Q-star (X*Q)‖ at he
  rw [star_mul,hQ.star_eq,hx.star_eq] at he
  refine ⟨z,hz,hn,?_,?_⟩ <;> rw [he]
  · let D := (Fintype.card (Fin (n+2)→Bool):ℂ)
    have hB := packetImage_unitary hm i
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (X*B) (star U*P*U*B) K
    rw [←sub_mul,CStarRing.norm_mul_mem_unitary _ hB,norm_sub_rev X] at h₁
    have h₂ := RHTower.norm_normalizedTrace_sub_le_l2OpNorm K (X*B)
    rw [norm_sub_rev K (X*B)] at h₂
    have hh := (Complex.re_le_norm _).trans (h₂.trans h₁)
    change (D⁻¹*K.trace-D⁻¹*(X*B).trace).re≤_ at hh
    rw [←div_eq_inv_mul,←div_eq_inv_mul,Complex.sub_re] at hh
    change (K.trace/D).re=sin t^2 at hsig
    rw [hsig] at hh
    have hf := flipped_trace X B Q hB (finitePauliMatrix_mem_unitary _)
      (finitePauliMatrix_mul_self _) (packetImage_flip hm hi hj hne)
    have ht' := pow_le_pow_left₀ (half_pos ht.1).le (short_sine ht) 2
    change ‖star U*P*U-X‖≤_ at hloc
    change ‖star U*P*U*B-K‖≤_ at hfit
    change 2*((X*B).trace/D).re≤_ at hf
    linarith only [ht',hf,hh,hloc,hfit,sq_nonneg t]
  · have hc : Commute P Q := (commute_onsitePauli_iff ..).mpr (Or.inl hne)
    have heq : X*Q-Q*X=(X-P)*Q-Q*(X-P) := by rw [sub_mul,mul_sub,hc.eq]; abel
    rw [heq]
    apply (norm_sub_le ..).trans
    have huQ : Q∈unitary _ := finitePauliMatrix_mem_unitary _
    rw [CStarRing.norm_mul_mem_unitary _ huQ,CStarRing.norm_mem_unitary_mul _ huQ]
    have hh := norm_sub_le_norm_sub_add_norm_sub X (star U*P*U) P
    rw [norm_sub_rev X (star U*P*U)] at hh
    change ‖star U*P*U-P‖≤3*t at hmove
    change ‖star U*P*U-X‖≤_ at hloc
    have htlim : t^2≤t := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left ht.2 ht.1.le
    linarith only [hh.trans (add_le_add hloc hmove),htlim,ht.1.le]

#print axioms guarded_spectral_reading
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
