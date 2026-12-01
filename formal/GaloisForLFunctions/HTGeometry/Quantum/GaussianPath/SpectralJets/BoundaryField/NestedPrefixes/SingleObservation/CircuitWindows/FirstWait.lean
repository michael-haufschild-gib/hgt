import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.Grid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ReturnWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.HighPrecision.ScalarWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # First affordable visits following a single late exterior-selected date -/
open Filter Set MeasureTheory Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open SharpOccupation
open private unit_overhead from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ReturnWindows
noncomputable section

/-- Mesh exclusion and a scalar recurrence bound give both endpoints
for the first physical wait from a particular date. -/
private theorem physical_wait {k C : ℕ} (H : selfAdjoint (Register (k+3))) (a : ℝ)
    (hav : ∀ i : Fin (2^(2^(k+3):ℕ)+1), ¬HasProjectiveCircuitApproximation (k+3) (9/80)
      (2^(k+3)/(32*(k+3+1))) (unitaryEvolution H.val (a+(i.val:ℝ))))
    (hu : ∀ s ε, windowHits H s ε 1⊆visitSet H (s+(k+3)^4) (ε+1/80))
    (hk : ∀ b : ℝ, ∃ u∈Icc b (b+(2:ℝ)^((2^(k+3):ℕ)^C)),
      HasProjectiveCircuitApproximation (k+3) (1/(2:ℝ)^(2^(k+3):ℕ)) 0 (unitaryEvolution H.val u))
    (hpay : nearHilbertContinuousCircuitBudget (k+3)+(k+3)^4≤2^(k+3)/(32*(k+3+1)))
    (s : ℕ) (hs : s≤nearHilbertContinuousCircuitBudget (k+3)) :
    PrecisionReturns.firstVisit H a s (1/10)-a ∈ Ioc ((2:ℝ)^(2^(k+3):ℕ)) ((2:ℝ)^((2^(k+3):ℕ)^C)) := by
  let D := 2^(k+3)
  let v := PrecisionReturns.firstVisit H a s (1/10)
  have hv := PrecisionReturns.firstVisit_isLeast H a s (by norm_num : (0:ℝ)<1/10)
  have hD : 8≤D := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k+3 by omega)
  constructor
  · by_contra! hshort
    change v-a≤(2:ℝ)^D at hshort
    let i : Fin (2^D+1) := ⟨⌊v-a⌋₊,Nat.lt_succ_of_le (by
      have hh := Nat.floor_mono hshort
      simpa only [show (2:ℝ)^D=((2^D:ℕ):ℝ) by norm_cast,Nat.floor_natCast] using hh)⟩
    have hlo : (i.val:ℝ)≤v-a := Nat.floor_le (sub_nonneg.mpr hv.1.1)
    have hhi : v-a<(i.val:ℝ)+1 := Nat.lt_floor_add_one _
    have hlocal : a+(i.val:ℝ)∈windowHits H s (1/10) 1 :=
      ⟨v,⟨by linarith only [hlo],by linarith only [hhi]⟩,hv.1.2⟩
    obtain ⟨z,hz,W,hW,hfit⟩ := hu s (1/10) hlocal
    apply hav i
    refine ⟨z,hz,W,hW.trans ((Nat.add_le_add_right hs _).trans hpay),?_⟩
    exact hfit.trans (by norm_num)
  · obtain ⟨u,htime,z,hz,W,hW,hfit⟩ := hk a
    have hd : (10:ℝ)≤(2:ℝ)^D := (by norm_num : (10:ℝ)≤2^8).trans
      (pow_le_pow_right₀ (by norm_num) hD)
    have htol : 1/(2:ℝ)^D≤1/10 := one_div_le_one_div_of_le (by norm_num) hd
    have hh := hv.2 ⟨htime.1,z,hz,W,hW.trans (Nat.zero_le _),hfit.trans htol⟩
    linarith only [hh,htime.2]


/-- A deterministic threshold works for every measurable choice of dates
which may inspect the entire infinite chain except one specified field.
Beyond it, even the first physical return to the near-Hilbert budget takes
doubly exponential time, simultaneously on the growing frozen prefixes. -/
theorem gaussian_exterior_first_wait :
    ∃ C : ℕ, ∀ o : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (o k)) → ∃ T : ℕ→ℕ, ∀ t : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (t k)) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := 2^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let a := o k ω+t k (eraseTerminal k ω)
        (T k:ℝ)≤t k (eraseTerminal k ω) → ∀ s ≤ nearHilbertContinuousCircuitBudget K,
          PrecisionReturns.firstVisit H a s (1/10)-a ∈ Ioc ((2:ℝ)^D) ((2:ℝ)^(D^C)) := by
  classical
  obtain ⟨C,hC⟩ := HighPrecision.gaussian_fine_scalar_windows
  refine ⟨C,?_⟩
  intro o ho
  let good (k N : ℕ) := ∀ t : PathPauliDisorder → ℝ, Measurable t → (∀ ω, (N:ℝ)≤t ω) →
    pathPauliDisorderLaw (gridHit k (o k) t) ≤ ENNReal.ofReal (4*(1/2:ℝ)^(2^(k+3):ℕ))
  let T (k : ℕ) := if h : ∃ N, good k N then Nat.find h else 0
  refine ⟨T,?_⟩
  intro t ht
  let f (k : ℕ) (ω : PathPauliDisorder) := max (T k:ℝ) (t k ω)
  let μ := pathPauliDisorderLaw
  haveI : IsProbabilityMeasure μ := by dsimp only [μ,pathPauliDisorderLaw]; infer_instance
  have hmass : Summable (fun k => μ.real (gridHit k (o k) (f k))) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).of_norm_bounded_eventually_nat
    filter_upwards [uniform_exterior_threshold] with k hk
    have hT : good k (T k) := by
      have hg : ∃ N, good k N := hk (o k) (ho k)
      simpa only [T,dif_pos hg] using Nat.find_spec hg
    have hm := hT (f k) (measurable_const.max (ht k)) (fun _ => le_max_left ..)
    have hD : k+2≤2^(k+3) := (show k+2≤k+3 by omega).trans (Nat.lt_two_pow_self (n:=k+3)).le
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc 4*(1/2:ℝ)^(2^(k+3):ℕ) ≤ 4*(1/2:ℝ)^(k+2) :=
           mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hD) (by norm_num)
         _ = _ := by rw [pow_add]; ring
  have havoid : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω∉gridHit k (o k) (f k) := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top μ _)] using hmass.tsum_ofReal_ne_top
  filter_upwards [havoid,gaussian_unit_hit_enlargement,hC] with ω hω hunit hupper
  filter_upwards [hω,hunit (1/80) (by norm_num),hupper,(tendsto_add_atTop_nat 3).eventually unit_overhead] with k hav hu hk hpay
  intro K D H a ha s hs
  apply physical_wait H a _ hu hk hpay s hs
  intro i hi
  apply hav
  refine ⟨i,?_⟩
  simpa only [a,f,max_eq_right ha,add_assoc] using hi

#print axioms gaussian_exterior_first_wait
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
