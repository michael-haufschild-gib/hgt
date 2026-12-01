import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.GuardedSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.PhaseAngles
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.IndependentSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.PhysicalTest

/-! # Matching a circuit-wire test to a local physical eigenphase -/

open Matrix Finset Set Real
open scoped Matrix.Norms.L2Operator Pointwise
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open OrderedSignals
open private probe_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.RequiredPairs
noncomputable section
variable {n : ℕ}
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- The wire labels and the local support survive the sign choice that
folds the resolved spectral angle into the arc around one. -/
theorem calibrated_wire_pair {e f : Fin (n+1)} (hm : e.succ=f.castSucc) {i j : Fin (n+2)}
    (hi : i∈tripleSites e f) (hj : j∈tripleSites e f) (hne : i≠j) (u : PathShell n)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    let S := incidentSites (tripleSites e f)
    let d := ‖pathHamiltonian (packetPerturbation e f u)‖
    let E := ∑ l∈S.biUnion pathIncidentLabels, |u l|
    let U := unitaryEvolution (pathHamiltonian u) t
    4*d*(2*E+d)≤1/256 →
      ∃ (w : WireTest (n+2)) (a : LocalReading (n+2)) (θ : ℝ),
        w.output=i ∧ w.input=j ∧ a.sites=S ∧ a.inFlip=w.flip ∧
        t^2/20≤|θ| ∧ |θ|≤2*t ∧ a.root=rootPhase θ ∧
        ‖star U*w.probe.val*U-a.outProbe.val‖≤t^2/128 := by
  intro S d E U hcal
  let P : unitary (Reg (n+2)) := ⟨packetProbe e i,finitePauliMatrix_mem_unitary _⟩
  let Q : unitary (Reg (n+2)) := ⟨packetProbe e j,finitePauliMatrix_mem_unitary _⟩
  have hP := probe_supported i (tripleAxis e i)
  have hQ := probe_supported j (tripleAxis e j)
  have hQS := IsSiteSupported.mono ((Finset.singleton_subset_iff.mpr hj).trans (show tripleSites e f⊆S from subset_union_left)) hQ
  have hp : IsSelfAdjoint P.val := (finitePauliMatrix_isHermitian _).isSelfAdjoint
  have hq : IsSelfAdjoint Q.val := (finitePauliMatrix_isHermitian _).isSelfAdjoint
  obtain ⟨X,hX,_,hclose,z,hz,hn,hl,hh⟩ := guarded_spectral_reading hm hi hj hne u ht hcal
  obtain ⟨θ,hs,htl,hth⟩ := signed_fourth_root z hn
  have hlow : t^2/20≤|θ| := by linarith only [htl,hl,sq_nonneg t]
  have hhigh : |θ|≤2*t := by
    have h := mul_le_mul_of_nonneg_left hh (show 0≤π/16 by positivity)
    linarith only [hth,h,mul_le_mul_of_nonneg_right pi_lt_four.le ht.1.le]
  rcases hs with hs|hs
  · let w : WireTest (n+2) := ⟨i,j,P,Q,hP,hQ,hp,hq⟩
    let a : LocalReading (n+2) := ⟨S,X,Q,hX,hQS,rootPhase θ,by rwa [hs]⟩
    exact ⟨w,a,θ,rfl,rfl,rfl,rfl,hlow,hhigh,rfl,hclose⟩
  · let w : WireTest (n+2) := ⟨i,j,-P,Q,hP.neg,hQ,hp.neg,hq⟩
    have hspec : (rootPhase θ)^4∈spectrum ℂ ((-X).val*Q.val) := by
      change (rootPhase θ)^4∈spectrum ℂ ((-X.val)*Q.val)
      rw [neg_mul,←spectrum.neg_eq,hs]
      exact Set.neg_mem_neg.mpr hz
    let a : LocalReading (n+2) := ⟨S,-X,Q,hX.neg,hQS,rootPhase θ,hspec⟩
    refine ⟨w,a,θ,rfl,rfl,rfl,rfl,hlow,hhigh,rfl,?_⟩
    change ‖star U*(-P.val)*U-(-X.val)‖≤_
    simpa only [mul_neg,neg_mul,neg_sub_neg,norm_sub_rev X.val] using
      (show ‖star U*P.val*U-X.val‖≤t^2/128 from hclose)

#print axioms calibrated_wire_pair
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
