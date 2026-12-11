import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ElapsedWindow.ContactMargin
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # The cost of forward pulses at the original first circuit return -/
open Set Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.SignedPulses
open PrecisionReturns
noncomputable section

/-- A time pulse along the physical Hamiltonian and an arbitrary circuit
of at most s gates reproduce the target, up to a common phase. -/
def pulseFit {K : ℕ} (H : selfAdjoint (Register K)) (v t e : ℝ) (s : ℕ) : Prop :=
  ∃ z : ℂ, ‖z‖=1 ∧ ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧
    ‖unitaryEvolution H.val v-z • (C.eval.val*unitaryEvolution H.val t)‖≤e

theorem pulse_iff {K : ℕ} (H : selfAdjoint (Register K)) (v t e : ℝ) (s : ℕ) :
    pulseFit H v t e s ↔ HasProjectiveCircuitApproximation K e s (unitaryEvolution H.val (v-t)) := by
  have eqn (C : TwoQubitCircuit K) (z : ℂ) :
      ‖unitaryEvolution H.val v-z • (C.eval.val*unitaryEvolution H.val t)‖=
        ‖unitaryEvolution H.val (v-t)-z • C.eval.val‖ := by
    rw [←unitaryEvolution_sub_mul H v t,←Matrix.smul_mul,←Matrix.sub_mul,
      CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary H.2 t)]
  constructor
  · rintro ⟨z,hz,C,hc,h⟩
    exact ⟨z,hz,C,hc,(eqn C z) ▸ h⟩
  · rintro ⟨z,hz,C,hc,h⟩
    exact ⟨z,hz,C,hc,(eqn C z).symm ▸ h⟩

private theorem forward_gap {K : ℕ} (H : selfAdjoint (Register K)) (a : ℝ) (s : ℕ) {e : ℝ}
    (he : 0<e) (hout : e<orbitCircuitDistance H s a) :
    let v := firstVisit H a s e
    pulseFit H v 0 e s ∧ ∀ τ t : ℝ, τ≤e → 0≤t → pulseFit H v t τ s →
      (t=0 ∧ e=τ) ∨ v-a<t := by
  intro v
  have hv := firstVisit_isLeast H a s he
  have noInterior : ¬orbitCircuitDistance H s v<e :=
    fun h => (lt_irrefl v) (ElapsedWindow.strict_of_first_margin H a s s he hout h)
  refine ⟨(pulse_iff H v 0 e s).mpr (by simpa only [sub_zero] using hv.1.2),?_⟩
  intro τ t hτ ht hf
  rcases lt_or_ge (v-a) t with h|h
  · exact Or.inr h
  have hf' := (pulse_iff H v t τ s).mp hf
  have hdist := (hasProjectiveCircuitApproximation_iff_infDist _ s τ).mp hf'
  change orbitCircuitDistance H s (v-t) ≤ τ at hdist
  have hu := hv.2 ⟨by linarith only [h],(hasProjectiveCircuitApproximation_iff_infDist _ s e).mpr (hdist.trans hτ)⟩
  have hz : t=0 := by change v≤v-t at hu; linarith only [hu,ht]
  rw [hz,sub_zero] at hdist
  exact Or.inl ⟨hz,(le_of_not_gt noInterior).trans hdist |>.antisymm hτ⟩

/-- At the first return after the original crossing, no positive physical
pulse through the elapsed wait can improve or even maintain the fit,
despite freely rechoosing the circuit at the same budget. -/
theorem gaussian_original_forward_gap :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let H : selfAdjoint (Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget N
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s ≤ P/2, let v := firstVisit H σ s (1/10)
          LocalPatches.localCrossingWidth N < v-σ ∧ pulseFit H v 0 (1/10) s ∧
            ∀ τ t : ℝ, τ≤1/10 → 0≤t → pulseFit H v t τ s →
              (t=0 ∧ (1/10:ℝ)=τ) ∨ v-σ<t := by
  filter_upwards [LocalPatches.gaussian_first_crossing_local_width] with ω hω
  filter_upwards [hω] with k hk
  intro N H P
  obtain ⟨σ,hσ,hlevel,hpre,hwait⟩ := hk
  have hpos : 0<σ := (show (0:ℝ) ≤ LocalPatches.localCrossingWidth N by
    dsimp only [LocalPatches.localCrossingWidth]; positivity).trans_lt hσ
  refine ⟨σ,hpos,hlevel,hpre,?_⟩
  intro s hs v
  obtain ⟨w,hw,hleast⟩ := hwait s hs
  have hEq : w=v := hleast.unique (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10))
  rw [hEq] at hw
  have hout : 1/10<orbitCircuitDistance H s σ := by
    apply lt_of_not_ge
    intro h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ s (1/10)).mpr h
    have hc : HasProjectiveCircuitApproximation N (1/10) P (unitaryEvolution H.val σ) :=
      ⟨z,hz,C,hC.trans (hs.trans (Nat.div_le_self ..)),hfit⟩
    have hd := (hasProjectiveCircuitApproximation_iff_infDist _ P (1/10)).mp hc
    change orbitCircuitDistance H P σ ≤ 1/10 at hd
    linarith only [hd,hlevel]
  exact ⟨by linarith only [hw],forward_gap H σ s (by norm_num) hout⟩

#print axioms gaussian_original_forward_gap
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.SignedPulses
