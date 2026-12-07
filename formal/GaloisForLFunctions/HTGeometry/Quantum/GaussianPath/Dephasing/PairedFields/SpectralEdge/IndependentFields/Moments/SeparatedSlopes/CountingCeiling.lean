import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.GasOctave
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.SumsetCovering
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Observables

/-! # The ceiling of the independent-field moment test on the chain

Local Pauli expectations lie in [-1,1], so the level vectors of the chain
lie in a cube whose dimension n is the number of couplings. By the covering
bound no weights on any levels have moment below e^{-n/2}/(2⌈qL⌉+1)^n. The
octave test is therefore vacuous unless the number of dates times the
circuit count is below e^{n/2}(2⌈qL/2⌉+1)^n: it certifies at most the gate
count allowed by counting the couplings, logarithmic in the date. -/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section

/-- The floor of the order-q moment on the chain at field size L. -/
def chainMomentFloor (n q : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-(Fintype.card (PathLabel n):ℝ)/2)/((2*⌈q*L⌉₊+1:ℕ):ℝ)^Fintype.card (PathLabel n)

/-- Every choice of levels and weights has moment at least the floor. -/
theorem chain_moment_floor (n : ℕ) (R : Finset (Fin (n+2) → Bool)) (h : Coeff n) {w : R → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j=1) (q : ℕ) {L : ℝ} (hL : 0<L) :
    chainMomentFloor n q L ≤ slopeMoment w
      (fun l (i : R) => FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val) q L := by
  have hb := slopeMoment_ge_box hw hsum
    (fun l (i : R) => FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val) q hL (X:=1)
    fun l i => ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.local_bound _ l i.val
  simpa only [chainMomentFloor,mul_one] using hb

/-- Below the floor no base field passes the moment test. -/
theorem moment_test_empty (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) {W μ L : ℝ}
    (q : ℕ) (hL : 0<L) (hμ : μ<chainMomentFloor n q (L/2)) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    {h : Coeff n | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
      slopeMoment w (v h) q (L/2) ≤ μ}=Set.univ := by
  intro R v
  refine Set.eq_univ_of_forall fun h => ?_
  rintro ⟨w,hw,hsum,hm⟩
  have hf := chain_moment_floor n R h (fun j => (hw j).1) hsum q (by linarith : 0<L/2)
  exact absurd (hf.trans hm) (not_le.mpr hμ)

/-- If the octave bound is informative, the number of dates times the
circuit count is below the reciprocal floor: the test never certifies
more gates than the count of the couplings allows. -/
theorem moment_octave_ceiling (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    {T L ρ W μ η B : ℝ} (hT : 0<T) (hL : 0<L) (hρ : 0<ρ) (hW : 0 ≤ W) (hμ : 0 ≤ μ)
    (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    (fieldLaw n).real {h | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
        slopeMoment w (v h) q (L/2) ≤ μ} +
      ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*μ/
        (1-(ε+B*η+ρ+1/4))^(2*q)) +
      4*Fintype.card (PathLabel n)*(r:ℝ)^2*W*L^2/(T*ρ)<1 →
    ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*chainMomentFloor n q (L/2)/
      (1-(ε+B*η+ρ+1/4))^(2*q))<1 := by
  intro R v hlt
  have hcp : 0<(1-(ε+B*η+ρ+1/4))^(2*q) := pow_pos (by linarith) _
  have hN : 0 ≤ atMostQuarterCircuitEntropyBound (n+2) s :=
    sum_nonneg fun k _ => by positivity
  have hd : (0:ℝ) ≤ (⌊T/(2*η)⌋₊:ℝ)+1 := by positivity
  have hread : 0 ≤ 4*Fintype.card (PathLabel n)*(r:ℝ)^2*W*L^2/(T*ρ) := by positivity
  by_cases hfl : chainMomentFloor n q (L/2) ≤ μ
  · have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hN) hcp.le) hd
    linarith only [h1,hlt,hread,measureReal_nonneg (μ:=fieldLaw n)
      (s:={h | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
        slopeMoment w (v h) q (L/2) ≤ μ})]
  · have hall := moment_test_empty n r hr (W:=W) q hL (not_le.mp hfl)
    have hone : (fieldLaw n).real {h | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
        slopeMoment w (v h) q (L/2) ≤ μ}=1 := by
      rw [hall]
      simp
    rw [hone] at hlt
    linarith only [hlt,hread,mul_nonneg hd (div_nonneg (mul_nonneg hN hμ) hcp.le)]

#print axioms chain_moment_floor
#print axioms moment_octave_ceiling
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
