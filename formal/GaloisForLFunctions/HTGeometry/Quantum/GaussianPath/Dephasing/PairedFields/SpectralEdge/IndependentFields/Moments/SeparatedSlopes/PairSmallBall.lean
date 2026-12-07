import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.Octave

/-! # A mean small-ball law covers every date of an octave

The exceptional event for the base field is a large total weight of
near-colliding pairs of order-q multisets of energy gradients. Markov's
inequality bounds it by the mean collision probability of a pair, so no
union over the exponentially many pairs is taken. -/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section

/-- Some date of [T/2,T] is affordable with s gates only on an event bounded
by the operator-norm tail, the mean probability that two distinct order-q
multisets of the first r levels have total energy gradients at squared
distance below δ, divided by the admitted collision weight c, the price of
all grid dates, and the frozen-basis reading error. -/
theorem mean_small_ball_octave (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r)
    {T L ρ δ η B c : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (hη : 0<η) (hB : 0 ≤ B)
    (hc : 0<c) (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        (meanCollisionProbability (fieldLaw n) (fun _ : R => (r:ℝ)⁻¹) v q δ/c +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((q.factorial:ℝ)/(r:ℝ)^q+c+Real.exp (-(L^2*δ)/8))/(1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr₀
  have h := collision_edge_octave n r hr hr₀ hT hL hρ hδ hη hB hc.le q s ε hε
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  exact near_collision_tail_mean (fieldLaw n) (fun _ => (inv_pos.mpr hr').le) v q δ hc

/-- The same bound when every pair of distinct multisets is a near-collision
with probability at most ψ. -/
theorem pair_small_ball_octave (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r)
    {T L ρ δ η B ψ c : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (hη : 0<η) (hB : 0 ≤ B)
    (hψ : 0 ≤ ψ) (hc : 0<c) (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    (∀ p ∈ (univ : Finset R).piAntidiag q, ∀ k ∈ (univ : Finset R).piAntidiag q, p ≠ k →
      (fieldLaw n).real {h | ∑ l, (slopeDifference (v h) p k l)^2<δ} ≤ ψ) →
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        (ψ/c +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((q.factorial:ℝ)/(r:ℝ)^q+c+Real.exp (-(L^2*δ)/8))/(1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v hball
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr₀
  have hone : ∑ _j : R, (r:ℝ)⁻¹=1 := by
    rw [sum_const,card_univ,Fintype.card_coe,firstRanks_card,nsmul_eq_mul]
    exact mul_inv_cancel₀ hr'.ne'
  have h := mean_small_ball_octave n r hr hr₀ hT hL hρ hδ hη hB hc q s ε hε
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  exact div_le_div_of_nonneg_right
    (meanCollisionProbability_le (fieldLaw n) (fun _ => (inv_pos.mpr hr').le) hone v q δ hψ hball) hc.le

#print axioms mean_small_ball_octave
#print axioms pair_small_ball_octave
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
