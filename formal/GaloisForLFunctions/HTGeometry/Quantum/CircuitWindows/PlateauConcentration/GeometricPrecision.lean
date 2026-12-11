import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactSynthesis.DimensionBounds.MaximumWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.MaximumIntervals.CriticalHeights

/-! # Same-error plateau quantiles across geometric precision levels -/

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration
open DiagonalSynthesis AccuracyScales.MaximumIntervals
noncomputable section

/-- Every more-than-doubling consumes a factor of two in the total growth
of the shifted maximum. Shifting by one also handles a zero initial cost. -/
private theorem doubling_count (M : ℕ → ℕ) (h : ∀ j, M j ≤ M (j+1)) (N : ℕ) :
    2^((Finset.range N).filter (fun j => 2*M j < M (j+1))).card * (M 0+1) ≤ M N+1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    split_ifs with hj
    · rw [Finset.card_insert_of_notMem (by simp),pow_succ]
      have hg := Nat.mul_le_mul_left 2 ih
      rw [mul_assoc,←mul_left_comm]
      exact hg.trans (by omega)
    · exact ih.trans (Nat.add_le_add_right (h N) _)


/-- The exponential floor at the starting tolerance cancels one power
of the Hilbert dimension in the budget for exceptional levels. -/
private theorem exception_price {K j m : ℕ}
    (hfloor : nearHilbertContinuousCircuitBudget K < m)
    (hcap : 2^j*(m+1) ≤ 35*(2^K)^2+1) :
    2^j ≤ 2304*(K+1)*2^K := by
  let D : ℕ := 2^K
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hd : 0 < 64*(K+1) := by positivity
  have hbase : D < m*(64*(K+1)) := (Nat.div_lt_iff_lt_mul hd).mp hfloor
  have hmore : (2^j)*D ≤ (35*D^2+1)*(64*(K+1)) := by
    calc (2^j)*D ≤ (2^j)*(m*(64*(K+1))) := Nat.mul_le_mul_left _ hbase.le
         _ = (2^j*m)*(64*(K+1)) := (mul_assoc ..).symm
         _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (2^j) (Nat.le_succ m)).trans hcap)
  have hnorm : 35*D^2+1 ≤ 36*D^2 := by
    have hpos : 0 < D^2 := pow_pos hD _
    omega
  apply Nat.le_of_mul_le_mul_right _ hD
  calc 2^j*D ≤ _ := hmore
       _ ≤ (36*D^2)*(64*(K+1)) := Nat.mul_le_mul_right _ hnorm
       _ = (2304*(K+1)*2^K)*D := by dsimp only [D]; ring

/-- Tolerances spaced so that q disjoint lag tests fit between successive levels. -/
def precisionLevel (η : ℝ) (q j : ℕ) : ℝ := η/(2*(q:ℝ))^j

private theorem level_step (η : ℝ) {q : ℕ} (hq : 0<q) (j : ℕ) :
    2*(q:ℝ)*precisionLevel η q (j+1) = precisionLevel η q j := by
  have hne : 2*(q:ℝ)≠0 := by positivity
  rw [precisionLevel,precisionLevel,pow_succ]
  field_simp [hne]

private theorem level_band {η : ℝ} (hη : η∈Ioc (0:ℝ) (11/25)) {q : ℕ} (hq : 0<q) (j : ℕ) :
    precisionLevel η q j ∈ Ioc (0:ℝ) (11/25) := by
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
  have hbase : 1≤2*(q:ℝ) := by linarith only [hq']
  refine ⟨div_pos hη.1 (by positivity),?_⟩
  exact (div_le_self hη.1.le (one_le_pow₀ hbase)).trans hη.2

/-- Except at the explicitly counted more-than-doublings, the physical
time fraction affordable below the same-error maximum divided by 4q is
at most one over q+1 in the long-record limit. The error term holds on
every finite interval, with the same constant for all starting times. -/
theorem gaussian_geometric_precision_plateaus :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      ∀ η ∈ Ioc (0:ℝ) (11/25), ∀ q : ℕ, 0<q → ∃ M : ℕ → ℕ,
        (∀ j, nearHilbertContinuousCircuitBudget K < M j ∧
          IsRecurrentOrbitCircuitMaximumAt H (precisionLevel η q j) (M j)) ∧
        (∀ N, let J := ((Finset.range N).filter (fun j => 2*M j < M (j+1))).card
          2^J*(M 0+1) ≤ 35*(2^K)^2+1 ∧ 2^J ≤ 2304*(K+1)*2^K) ∧
        ∀ j, M (j+1) ≤ 2*M j → ∃ B ≥ (0:ℝ), ∀ s : ℕ, 4*s*q < M (j+1) →
          ∀ a T : ℝ, 0≤T →
            ((q:ℝ)+1)*volume.real ({t | HasProjectiveCircuitApproximation K
              (precisionLevel η q (j+1)) s (unitaryEvolution H.val t)} ∩ Icc a (a+T)) ≤ T+B := by
  filter_upwards [gaussian_pauli_prefix_maximum_and_occupation_quantiles] with ω how
  filter_upwards [how] with k hk
  intro K u H η hη q hq
  choose M hfloor hmax B hB hocc using fun j => hk (precisionLevel η q j) (level_band hη hq j)
  have step := level_step η hq
  have hmono (j : ℕ) : M j≤M (j+1) := by
    obtain ⟨t,ht⟩ := required_at_some_date (hmax j)
    obtain ⟨c,hc,C,hC,he⟩ := (hmax (j+1)).1 t
    have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
    have hfac : 1≤2*(q:ℝ) := by linarith only [hq']
    have he' : precisionLevel η q (j+1) ≤ precisionLevel η q j := by
      rw [←step j]
      exact le_mul_of_one_le_left (level_band hη hq _).1.le hfac
    exact ht _ ⟨c,hc,C,hC,he.trans he'⟩
  refine ⟨M,fun j => ⟨hfloor j,hmax j⟩,?_,?_⟩
  · intro N J
    have hcap := (doubling_count M hmono N).trans (Nat.add_le_add_right
      (MultiplexedPhases.maximum_le_dimension_squared (by dsimp [K]; omega)
        H (level_band hη hq _).1.le (hmax N)) 1)
    exact ⟨hcap,exception_price (hfloor 0) hcap⟩
  · intro j hj
    refine ⟨B j,hB j,?_⟩
    intro s hs
    have hs' : 2*s*q < M j := by
      rw [show 4*s*q=2*(2*s*q) by ring] at hs
      omega
    exact hocc j q s hq hs' _ (level_band hη hq _).1.le (step j).le

#print axioms gaussian_geometric_precision_plateaus
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration
