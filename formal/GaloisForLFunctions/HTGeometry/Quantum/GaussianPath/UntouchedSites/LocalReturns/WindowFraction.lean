import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.EvolutionOverlap

/-! # Expensive dates fill a fixed share of every window

For a Hermitian H on N qubits the overlap deficit of exp(-itH) is a sum
of cosine sums over level pairs. Its average over any window [a,b] is at
least (1 - 2/(Ω(b-a))) times the total mass at frequencies of size at
least Ω, and that mass is bounded below through the sizes of [H,σ] and
[H,[H,σ]] for the single-site Pauli matrices σ. Since a circuit of s gates
at error ε caps the deficit at 12 s + 6 ε² N, the dates of the window at
which no such circuit exists have measure bounded below, for every window
at every time and with no hypothesis on the spectrum of H. -/

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section
variable {N : ℕ}

/-- Normalized squared size of [H,σ] for the Pauli matrix a at site v. -/
def secondMoment (H : SpinMatrix (Fin N)) (k : Fin N × Fin 3) : ℝ :=
  frobSq (H*spin k.1 k.2-spin k.1 k.2*H)/Fintype.card (Fin N → Bool)

/-- Normalized squared size of [H,[H,σ]]. -/
def fourthMoment (H : SpinMatrix (Fin N)) (k : Fin N × Fin 3) : ℝ :=
  frobSq (H*(H*spin k.1 k.2-spin k.1 k.2*H)-(H*spin k.1 k.2-spin k.1 k.2*H)*H)/
    Fintype.card (Fin N → Bool)

/-- Mass of the level pairs of frequency at least Ω seen by one Pauli matrix. -/
def siteHighMass {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) (Ω : ℝ) (k : Fin N × Fin 3) : ℝ :=
  highMass (pairWeight hH (spin k.1 k.2)) (pairFrequency hH) Ω

theorem siteHighMass_nonneg {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) (Ω : ℝ)
    (k : Fin N × Fin 3) : 0 ≤ siteHighMass hH Ω k :=
  highMass_nonneg (pairWeight_nonneg hH _) Ω

/-- The deficit of the evolution in spectral form. -/
theorem overlapDeficit_evolution {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) (t : ℝ) :
    overlapDeficit (unitaryEvolution H t) =
      ∑ k : Fin N × Fin 3, (1-∑ j : (Fin N → Bool) × (Fin N → Bool),
        pairWeight hH (spin k.1 k.2) j*Real.cos (pairFrequency hH j*t)) := by
  unfold overlapDeficit
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro a _
  rw [returnOverlap_unitaryEvolution hH (spin_isHermitian v a)]

theorem continuous_overlapDeficit_evolution {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) :
    Continuous fun t : ℝ => overlapDeficit (unitaryEvolution H t) := by
  have he : (fun t : ℝ => overlapDeficit (unitaryEvolution H t)) = fun t =>
      ∑ k : Fin N × Fin 3, (1-∑ j : (Fin N → Bool) × (Fin N → Bool),
        pairWeight hH (spin k.1 k.2) j*Real.cos (pairFrequency hH j*t)) :=
    funext fun t => overlapDeficit_evolution hH t
  rw [he]
  exact continuous_finsetSum _ fun k _ => continuous_const.sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

/-- Window integral of the deficit: every Pauli matrix contributes its
high-frequency mass times the window length less 2/Ω. -/
theorem integral_overlapDeficit_ge {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {a b Ω : ℝ}
    (hab : a ≤ b) (hΩ : 0<Ω) :
    ((b-a)-2/Ω)*∑ k : Fin N × Fin 3, siteHighMass hH Ω k ≤
      ∫ t in a..b, overlapDeficit (unitaryEvolution H t) := by
  have he : (fun t : ℝ => overlapDeficit (unitaryEvolution H t)) = fun t =>
      ∑ k : Fin N × Fin 3, (1-∑ j : (Fin N → Bool) × (Fin N → Bool),
        pairWeight hH (spin k.1 k.2) j*Real.cos (pairFrequency hH j*t)) :=
    funext fun t => overlapDeficit_evolution hH t
  have hc (k : Fin N × Fin 3) : Continuous fun t : ℝ => ∑ j : (Fin N → Bool) × (Fin N → Bool),
      pairWeight hH (spin k.1 k.2) j*Real.cos (pairFrequency hH j*t) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hF := intervalIntegral.integral_finsetSum (μ:=volume) (a:=a) (b:=b)
    (s:=(univ : Finset (Fin N × Fin 3)))
    (f:=fun k (t : ℝ) => 1-∑ j : (Fin N → Bool) × (Fin N → Bool),
      pairWeight hH (spin k.1 k.2) j*Real.cos (pairFrequency hH j*t))
    fun k _ => (continuous_const.sub (hc k)).intervalIntegrable a b
  rw [he,hF,mul_sum]
  apply sum_le_sum
  intro k _
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    ((hc k).intervalIntegrable a b),intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have h := integral_cosineSum_le (pairWeight_nonneg hH (spin k.1 k.2))
    (ω:=pairFrequency hH) hab hΩ
  rw [sum_pairWeight hH (spin_isHermitian k.1 k.2) (spin_sq k.1 k.2)] at h
  unfold siteHighMass
  linarith only [h]

/-- In every window the dates at which no circuit of s gates approximates
exp(-itH) within ε have measure bounded below by the high-frequency masses. -/
theorem expensive_dates {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {ε : ℝ} (s : ℕ)
    {a b Ω : ℝ} (hab : a ≤ b) (hΩ : 0<Ω) (hθ : 12*(s:ℝ)+6*ε^2*N ≤ 6*N) :
    ((b-a)-2/Ω)*(∑ k : Fin N × Fin 3, siteHighMass hH Ω k)-(12*s+6*ε^2*N)*(b-a) ≤
      (6*N-(12*s+6*ε^2*N))*volume.real
        ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b) := by
  have hU (t : ℝ) : unitaryEvolution H t ∈ unitary (SpinMatrix (Fin N)) :=
    unitaryEvolution_mem_unitary (Matrix.isHermitian_iff_isSelfAdjoint.mp hH) t
  have hm := measure_gt_ge (continuous_overlapDeficit_evolution hH) (12*(s:ℝ)+6*ε^2*N) hab
    (G:=6*N) fun t _ => overlapDeficit_le (hU t)
  have hsub : {t | 12*(s:ℝ)+6*ε^2*N<overlapDeficit (unitaryEvolution H t)} ∩ Set.Icc a b ⊆
      {t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b :=
    Set.inter_subset_inter_left _ fun t ht => not_approximation_of_deficit (hU t) ht
  have hfin : volume ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩
      Set.Icc a b) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hmono := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (sub_nonneg.mpr hθ)
  linarith only [hm,hmono,integral_overlapDeficit_ge hH hab hΩ]

/-- Moment form. If on a set G of Pauli matrices [H,σ] has normalized
squared size at least μ₂ ≥ Ω² and [H,[H,σ]] at most M₄, each contributes
mass at least (μ₂ - Ω²)²/M₄ to the frequencies of size at least Ω. -/
theorem siteHighMass_ge {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {Ω μ₂ M₄ : ℝ}
    (hΩ : Ω^2 ≤ μ₂) (hM : 0<M₄) {k : Fin N × Fin 3} (h2 : μ₂ ≤ secondMoment H k)
    (h4 : fourthMoment H k ≤ M₄) : (μ₂-Ω^2)^2/M₄ ≤ siteHighMass hH Ω k := by
  have hp := pairWeight_nonneg hH (spin k.1 k.2)
  have hpz := highMass_ge hp (sum_pairWeight hH (spin_isHermitian k.1 k.2) (spin_sq k.1 k.2))
    (ω:=pairFrequency hH) (Ω:=Ω) (by
      rw [sum_pairWeight_sq]
      exact hΩ.trans h2)
  rw [sum_pairWeight_sq,sum_pairWeight_fourth] at hpz
  change (secondMoment H k-Ω^2)^2 ≤ fourthMoment H k*siteHighMass hH Ω k at hpz
  have h0 := siteHighMass_nonneg hH Ω k
  rw [div_le_iff₀ hM]
  have hsq : (μ₂-Ω^2)^2 ≤ (secondMoment H k-Ω^2)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hΩ) (by linarith only [h2]) 2
  nlinarith only [hpz,hsq,mul_le_mul_of_nonneg_right h4 h0]

/-- Gate floor on a share of every window from commutator sizes alone. -/
theorem expensive_dates_of_moments {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {ε : ℝ} (s : ℕ)
    {a b Ω μ₂ M₄ : ℝ} (hΩ : 0<Ω) (hw : 2/Ω ≤ b-a) (hθ : 12*(s:ℝ)+6*ε^2*N ≤ 6*N)
    (hμ : Ω^2 ≤ μ₂) (hM : 0<M₄) (G : Finset (Fin N × Fin 3))
    (hG : ∀ k ∈ G, μ₂ ≤ secondMoment H k ∧ fourthMoment H k ≤ M₄) :
    ((b-a)-2/Ω)*(G.card*((μ₂-Ω^2)^2/M₄))-(12*s+6*ε^2*N)*(b-a) ≤
      (6*N-(12*s+6*ε^2*N))*volume.real
        ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b) := by
  have hab : a ≤ b := by
    have h0 : 0<2/Ω := by positivity
    linarith only [hw,h0]
  have hsum : (G.card:ℝ)*((μ₂-Ω^2)^2/M₄) ≤ ∑ k : Fin N × Fin 3, siteHighMass hH Ω k := by
    calc
      (G.card:ℝ)*((μ₂-Ω^2)^2/M₄)=∑ _k ∈ G, (μ₂-Ω^2)^2/M₄ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ k ∈ G, siteHighMass hH Ω k :=
        sum_le_sum fun k hk => siteHighMass_ge hH hμ hM (hG k hk).1 (hG k hk).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun k => siteHighMass_nonneg hH Ω k
  have h := expensive_dates hH s hab hΩ hθ (ε:=ε)
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hw)
  linarith only [h,hmul]

/-- The fourth moment is a normalized squared size. -/
theorem fourthMoment_nonneg (H : SpinMatrix (Fin N)) (k : Fin N × Fin 3) :
    0 ≤ fourthMoment H k := by
  unfold fourthMoment frobSq
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Sum form. The Pauli matrices of a set G together carry mass at least
(∑ m₂ - |G| Ω²)² / ∑ m₄ at frequencies of size at least Ω; no single
matrix needs a lower bound on m₂ or an upper bound on m₄. -/
theorem sum_siteHighMass_ge {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {Ω : ℝ}
    (G : Finset (Fin N × Fin 3)) (hΩ : G.card*Ω^2 ≤ ∑ k ∈ G, secondMoment H k) :
    ((∑ k ∈ G, secondMoment H k)-G.card*Ω^2)^2 ≤
      (∑ k ∈ G, fourthMoment H k)*∑ k ∈ G, siteHighMass hH Ω k := by
  have hterm (k : Fin N × Fin 3) : secondMoment H k-Ω^2 ≤
      √(fourthMoment H k)*√(siteHighMass hH Ω k) := by
    by_cases h : Ω^2 ≤ secondMoment H k
    · have hpz := highMass_ge (pairWeight_nonneg hH (spin k.1 k.2))
        (sum_pairWeight hH (spin_isHermitian k.1 k.2) (spin_sq k.1 k.2))
        (ω:=pairFrequency hH) (Ω:=Ω) (by
          rw [sum_pairWeight_sq]
          exact h)
      rw [sum_pairWeight_sq,sum_pairWeight_fourth] at hpz
      change (secondMoment H k-Ω^2)^2 ≤ fourthMoment H k*siteHighMass hH Ω k at hpz
      rw [←Real.sqrt_mul (fourthMoment_nonneg H k)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpz)
    · exact (sub_neg.mpr (not_le.mp h)).le.trans
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum : (∑ k ∈ G, secondMoment H k)-G.card*Ω^2 ≤
      ∑ k ∈ G, √(fourthMoment H k)*√(siteHighMass hH Ω k) := by
    have he : (∑ k ∈ G, secondMoment H k)-G.card*Ω^2=∑ k ∈ G, (secondMoment H k-Ω^2) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [he]
    exact sum_le_sum fun k _ => hterm k
  have hcs := sum_mul_sq_le_sq_mul_sq G (fun k => √(fourthMoment H k))
    (fun k => √(siteHighMass hH Ω k))
  have e1 (k : Fin N × Fin 3) : √(fourthMoment H k)^2=fourthMoment H k :=
    Real.sq_sqrt (fourthMoment_nonneg H k)
  have e2 (k : Fin N × Fin 3) : √(siteHighMass hH Ω k)^2=siteHighMass hH Ω k :=
    Real.sq_sqrt (siteHighMass_nonneg hH Ω k)
  simp only [e1,e2] at hcs
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hΩ) hsum 2).trans hcs

/-- Share form. Total mass κN at frequencies of size at least Ω and a cost
threshold 12 s + 6 ε² N ≤ κN/4 leave a share κ/24 of every window of length
at least 4/Ω without a circuit of s gates at error ε. -/
theorem expensive_share {H : SpinMatrix (Fin N)} (hH : H.IsHermitian) {ε : ℝ} (s : ℕ)
    {a b Ω κ : ℝ} (hΩ : 0<Ω) (hw : 4/Ω ≤ b-a) (hκ : κ ≤ 24) (hN : 0<N)
    (hmass : κ*N ≤ ∑ k : Fin N × Fin 3, siteHighMass hH Ω k)
    (hθ : 12*(s:ℝ)+6*ε^2*N ≤ κ*N/4) :
    κ/24*(b-a) ≤ volume.real
      ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b) := by
  have hNr : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have h4 : 0<4/Ω := by positivity
  have hab : a ≤ b := by linarith only [hw,h4]
  have h2 : 2/Ω=4/Ω/2 := by ring
  have hκN := mul_le_mul_of_nonneg_right hκ hNr.le
  have h := expensive_dates hH s hab hΩ (by linarith only [hθ,hκN]) (ε:=ε)
  have hV0 : 0 ≤ volume.real
      ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b) :=
    measureReal_nonneg
  have hθ0 : 0 ≤ 12*(s:ℝ)+6*ε^2*N := by positivity
  have hM0 : 0 ≤ ∑ k : Fin N × Fin 3, siteHighMass hH Ω k :=
    sum_nonneg fun k _ => siteHighMass_nonneg hH Ω k
  have hba : 0 ≤ (b-a)/2 := by linarith only [hw,h4]
  have h1 : (b-a)/2*(κ*N) ≤ ((b-a)-2/Ω)*∑ k : Fin N × Fin 3, siteHighMass hH Ω k :=
    (mul_le_mul_of_nonneg_left hmass hba).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hw,h2]) hM0)
  have h3 : (12*(s:ℝ)+6*ε^2*N)*(b-a) ≤ κ*N/4*(b-a) :=
    mul_le_mul_of_nonneg_right hθ (by linarith only [hba])
  have h5 := mul_le_mul_of_nonneg_right
    (show 6*(N:ℝ)-(12*(s:ℝ)+6*ε^2*N) ≤ 6*N by linarith only [hθ0]) hV0
  have h6 : (N:ℝ)*(κ/24*(b-a)) ≤ N*volume.real
      ({t | ¬HasProjectiveCircuitApproximation N ε s (unitaryEvolution H t)} ∩ Set.Icc a b) := by
    linarith only [h,h1,h3,h5]
  exact le_of_mul_le_mul_left h6 hNr

#print axioms expensive_dates
#print axioms expensive_dates_of_moments
#print axioms sum_siteHighMass_ge
#print axioms expensive_share
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns