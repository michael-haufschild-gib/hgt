import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCapture
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.Capacity

/-! # A doubly exponential grid after one exterior-selected observation -/
open Filter Set MeasureTheory Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
noncomputable section

/-- A grid covers the full forward interval after allowing for the cost of
one unit of evolution at each mesh point. -/
def gridHit (k : ℕ) (o t : PathPauliDisorder → ℝ) : Set PathPauliDisorder :=
  let K := k+3
  let D := 2^K
  {ω | ∃ i : Fin (2^D+1), HasProjectiveCircuitApproximation K (9/80) (D/(32*(K+1)))
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) (o ω+(t (eraseTerminal k ω)+(i.val:ℝ))))}

/-- On every sufficiently large register, one late exterior-selected date
starts a grid of consecutive observations of length two to the Hilbert
dimension with summably small failure probability. -/
theorem eventually_grid_probability :
    ∀ᶠ k : ℕ in atTop, ∀ o : PathPauliDisorder → ℝ, Measurable o → ∀ t : ℕ → PathPauliDisorder → ℝ, (∀ n, Measurable (t n)) →
      (∀ᵐ ω ∂pathPauliDisorderLaw, Tendsto (fun n => t n (eraseTerminal k ω)) atTop atTop) →
      ∀ᶠ n in atTop, pathPauliDisorderLaw (gridHit k o (t n)) ≤ ENNReal.ofReal (4*(1/2:ℝ)^(2^(k+3):ℕ)) := by
  filter_upwards [(tendsto_add_atTop_nat 3).eventually eventually_frame_capacity] with k hcap
  intro o ho t ht hdiv
  let K := k+3
  let D := 2^K
  let s := D/(32*(K+1))
  let L := 2^D+1
  let a := (1/4:ℝ)^D
  have ha : 0<a := pow_pos (by norm_num) _
  let A (i : Fin L) (n : ℕ) := {ω | HasProjectiveCircuitApproximation K (9/80) s
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) (o ω+(t n (eraseTerminal k ω)+(i.val:ℝ))))}
  have hcell (i : Fin L) : ∀ᶠ n in atTop, pathPauliDisorderLaw (A i n)≤ENNReal.ofReal (2*a) := by
    have hdate := original_circuit_capture k s (by norm_num : (9/80:ℝ)<1/8) o ho
      (fun n ω => t n ω+(i.val:ℝ)) (fun n => (ht n).add_const _) (hdiv.mono fun _ h =>
        tendsto_atTop_add_const_right atTop _ h)
    have hh : atTop.limsup (fun n => pathPauliDisorderLaw (A i n)) < ENNReal.ofReal (2*a) :=
      (hdate.trans hcap).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ha]))
    exact (eventually_lt_of_limsup_lt hh).mono fun _ h => h.le

  have hL : (L:ℝ)≤2*(2:ℝ)^D := by
    have h1 : 1≤(2:ℝ)^D := one_le_pow₀ (by norm_num)
    dsimp only [L]; push_cast; linarith only [h1]
  have hscale : (L:ℝ)*(2*a)≤4*(1/2:ℝ)^D := by
    calc
      _ ≤ (2*(2:ℝ)^D)*(2*a) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = 4*(1/2:ℝ)^D := by dsimp only [a]; rw [show (1/2:ℝ)=2*(1/4) by norm_num,mul_pow]; ring

  filter_upwards [Filter.eventually_all.mpr hcell] with n hn
  have hgrid : gridHit k o (t n)=⋃ i : Fin L, A i n := by
    ext ω
    change (∃ i : Fin L, ω∈A i n) ↔ ω∈⋃ i : Fin L, A i n
    simp only [mem_iUnion]
  rw [hgrid]
  have hs := (measure_iUnion_fintype_le pathPauliDisorderLaw (fun i => A i n)).trans (Finset.sum_le_sum fun i _ => hn i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply hs.trans
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg L)]
  exact ENNReal.ofReal_le_ofReal hscale

#print axioms eventually_grid_probability
/-- One deterministic threshold works for every measurable choice of a
date from the exterior. Otherwise a sequence of progressively later
violating choices would contradict the one-field limit. -/
theorem uniform_exterior_threshold :
    ∀ᶠ k : ℕ in atTop, ∀ o : PathPauliDisorder → ℝ, Measurable o → ∃ T : ℕ, ∀ t : PathPauliDisorder → ℝ, Measurable t →
      (∀ ω, (T:ℝ)≤t ω) →
      pathPauliDisorderLaw (gridHit k o t) ≤ ENNReal.ofReal (4*(1/2:ℝ)^(2^(k+3):ℕ)) := by
  classical
  filter_upwards [eventually_grid_probability] with k hk o ho
  by_contra! h
  choose t ht hbase hbad using h
  have hlim : ∀ᵐ ω ∂pathPauliDisorderLaw, Tendsto (fun n => t n (eraseTerminal k ω)) atTop atTop :=
    .of_forall fun ω => tendsto_atTop_mono (fun n => hbase n (eraseTerminal k ω)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := (hk o ho t ht hlim).exists
  exact (hbad n).not_ge hn

#print axioms uniform_exterior_threshold
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
