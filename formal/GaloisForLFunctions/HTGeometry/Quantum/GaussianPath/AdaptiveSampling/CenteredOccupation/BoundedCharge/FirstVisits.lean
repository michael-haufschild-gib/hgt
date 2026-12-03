import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.PhysicalRates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.GaussianLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.ShortWord

/-! # Affordable ticks on the clock from the original crossing through a first visit -/

open Filter Set MeasureTheory Real Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
open SharpOccupation EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section

private theorem measurable_visits {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε : ℝ) :
    MeasurableSet (visitSet H s ε) := by
  rw [show visitSet H s ε = {t | orbitCircuitDistance H s t ≤ ε} from
    Set.ext fun _ => hasProjectiveCircuitApproximation_iff_infDist _ _ _]
  exact (isClosed_le (orbitCircuitDistance_lipschitz H s).continuous continuous_const).measurableSet

/-- Every scalar hit is inherited one tick later by the circuit at the first
visit. Only the last scalar tick can fall beyond the observed prefix. -/
private theorem translate_prefix {K : ℕ} (H : selfAdjoint (Register K)) {s : ℕ}
    {σ τ η δ : ℝ} (hfit : σ+τ∈visitSet H s η) (N : ℕ) :
    (timeLaw 0 τ N).real (visitSet H 0 δ)≤
      (timeLaw σ τ N).real (visitSet H s (δ+η))+1/((N:ℝ)+1) := by
  classical
  let p (i : ℕ) := 0+(i:ℝ)*τ∈visitSet H 0 δ
  let q (i : ℕ) := σ+(i:ℝ)*τ∈visitSet H s (δ+η)
  have h (i : ℕ) (hi : p i) : q (i+1) := by
    have hu := unitaryEvolution_sub_mul H (σ+((i+1:ℕ):ℝ)*τ) (σ+τ)
    rw [show σ+((i+1:ℕ):ℝ)*τ-(σ+τ)=(i:ℝ)*τ by push_cast; ring] at hu
    have hscalar : HasProjectiveCircuitApproximation K δ 0 (unitaryEvolution H.val ((i:ℝ)*τ)) := by
      simpa only [p,zero_add,visitSet,mem_setOf_eq] using hi
    simpa only [q,visitSet,mem_setOf_eq,zero_add,hu] using
      LocalPatches.approx_product (unitaryEvolution_mem_unitary H.2 (σ+τ)) hscalar hfit
  have hc : Nat.count p (N+1)≤Nat.count q (N+1)+1 := by
    have hd : Nat.count p N≤Nat.count (fun i => q (i+1)) N := Nat.count_mono_left fun i _ => h i
    rw [Nat.count_succ p,Nat.count_succ' q]
    split <;> omega
  rw [timeLaw,timeLaw,prefix_count _ _ (measurable_visits ..),prefix_count _ _ (measurable_visits ..),←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

/-- After the original robust crossing, each original s-gate return sets
its own clock. At observation error δ+η the lower occupation base can be
any number below the scalar arc width for δ, even for a resonant step. -/
theorem gaussian_first_visit_clock_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ δ∈Ioo (0:ℝ) (sqrt 2), ∀ a∈Ioo (0:ℝ) (physicalArc δ),
      ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := (2:ℕ)^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          ∀ s≤P, ∀ η∈Ioc (0:ℝ) (1/10), let v := PrecisionReturns.firstVisit H σ s η
            0<v-σ ∧ ∀ᶠ M : ℕ in atTop, a^D<(timeLaw σ (v-σ) M).real (visitSet H s (δ+η)) := by
  filter_upwards [gaussian_identity_clock_lower,PrecisionReturns.gaussian_first_crossing_precision_wait] with ω hl hw
  intro δ hδ a ha
  obtain ⟨b,hab,hby⟩ := exists_between ha.2
  filter_upwards [hl δ hδ b ⟨ha.1.trans hab,hby⟩,hw] with k hlo hσ
  intro K D H P
  obtain ⟨σ,hpos,hcross,hpre,_⟩ := hσ
  refine ⟨σ,hpos,hcross,hpre,?_⟩
  intro s hs η hη v
  have hv := (PrecisionReturns.firstVisit_isLeast H σ s hη.1).1
  have hτ : 0<v-σ := by
    apply sub_pos.mpr (lt_of_le_of_ne hv.1 ?_)
    rintro heq
    obtain ⟨z,hz,C,hC,he⟩ := hv.2
    have hh : orbitCircuitDistance H P v≤η := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans hs,he⟩
    change σ = v at heq
    rw [←heq] at hh
    linarith only [hcross,hh,hη.2]
  refine ⟨hτ,?_⟩
  have hfit : σ+(v-σ)∈visitSet H s η := by
    rw [show σ+(v-σ)=v by ring]
    exact hv.2
  have hgap : 0<b^D-a^D := sub_pos.mpr (pow_lt_pow_left₀ hab ha.1.le (Nat.two_pow_pos _).ne')
  have herr := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).eventually_lt_const hgap
  filter_upwards [hlo (v-σ) hτ.ne',herr] with M hM hsmall
  have hc := translate_prefix H (δ:=δ) hfit M
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one] at hsmall
  linarith only [hM,hsmall,hc]

/-- At fixed observation error, a sufficiently accurate first visit gives
the sharp occupation exponent on its own affine clock. The precision
cutoff depends only on the error and the requested lower exponential base. -/
theorem gaussian_fine_first_visit_clock_rates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε∈Ioo (0:ℝ) (sqrt 2), ∀ a∈Ioo (0:ℝ) (physicalArc ε),
      ∃ η₀>0, ∀ b>physicalArc ε, ∃ q : ℕ, 0<q ∧ ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := (2:ℕ)^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          ∀ s≤P, ∀ η∈Ioc (0:ℝ) η₀, let Δ := PrecisionReturns.firstVisit H σ s η-σ
            0<Δ ∧ ∀ᶠ M : ℕ in atTop, ∀ j∈Icc s (D/(q*(K+1))),
              (timeLaw σ Δ M).real (visitSet H j ε)∈Ioo (a^D) (b^D) := by
  filter_upwards [gaussian_first_visit_clock_floor,gaussian_hilbert_budget] with ω hl hu
  intro ε hε a ha
  have hcont : Continuous physicalArc := by unfold physicalArc; fun_prop
  have hleft : ∀ᶠ δ in 𝓝[<] ε, a<physicalArc δ :=
    (hcont.continuousAt.eventually_const_lt ha.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hpos,haδ⟩ := ((show ∀ᶠ δ in 𝓝[<] ε, δ<ε from self_mem_nhdsWithin).and
    (((eventually_gt_nhds hε.1).filter_mono nhdsWithin_le_nhds).and hleft)).exists
  let η₀ := min (1/10:ℝ) (ε-δ)
  refine ⟨η₀,lt_min (by norm_num) (sub_pos.mpr hδ),?_⟩
  intro b hb
  obtain ⟨hx,htol⟩ := physicalArc_spec hε.1 hε.2
  let x := physicalArc ε
  have hlim := (tendsto_const_nhds (x:=log x)).add (tendsto_const_div_atTop_nhds_zero_nat (32*log 2))
  obtain ⟨q,hq,hlog⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually_lt_const (by rw [add_zero]; exact Real.log_lt_log hx.1 hb))).exists
  refine ⟨q,hq,?_⟩
  filter_upwards [hl δ ⟨hpos,hδ.trans hε.2⟩ a ⟨ha.1,haδ⟩,hu q hq x hx b (hx.1.trans hb) hlog] with k hlo hup
  intro K D H P
  obtain ⟨σ,hσ,hcross,hpre,hrec⟩ := hlo
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro s hs η hη Δ
  obtain ⟨hΔ,hlo⟩ := hrec s hs η ⟨hη.1,hη.2.trans (min_le_left ..)⟩
  refine ⟨hΔ,?_⟩
  have he : δ+η≤ε := by linarith only [hη.2.trans (min_le_right (1/10:ℝ) (ε-δ))]
  filter_upwards [hlo,hup σ Δ hΔ.ne'] with M hM hU
  intro j hj
  refine ⟨hM.trans_le (measureReal_mono ?_ (measure_ne_top _ _)),?_⟩
  · rintro t ⟨z,hz,C,hC,hh⟩
    exact ⟨z,hz,C,hC.trans hj.1,hh.trans he⟩
  · simpa only [x,htol] using hU j hj.2

#print axioms gaussian_first_visit_clock_floor
#print axioms gaussian_fine_first_visit_clock_rates
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
