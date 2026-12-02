import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.PhysicalReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.Forecasts.ExponentialScale

/-! # Exclusion of exponential lists of trimmed energy tables at all late dates -/

open MeasureTheory Filter Set Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Each template observes every coupling except one longitudinal field.
For any two bases 1<a<τ, even aᴷ such templates at every site miss all
translated energy tables beyond τᴷ, on more than D/(2K¹⁷) labels. -/
theorem gaussian_late_tables {a τ : ℝ} (ha : 1<a) (hτ : a<τ) (A : ℝ) (hA : 0≤A)
    (m : (k : ℕ) → (v : Fin (k+3)) → Fin ⌊a^(k+3)⌋₊ →
      (Visible (n:=k+1) v→ℝ) → (Fin (k+3)→Bool) → ℝ) (hm : ∀ k v l, Measurable (m k v l)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let h := (pathPauliDisorderShell ω (k+1)).ofLp
      ∀ (v : Fin K) (l : Fin ⌊a^K⌋₊) (t c : ℝ), τ^K≤t →
        ∀ S : Finset (Fin K→Bool), (S.card:ℝ)≤(2:ℝ)^K/(2*(K:ℝ)^17) →
          ∃ i∉S, A < |t*energy h i-m k v l (visibleFields v h) i-c| := by
  obtain ⟨b,hab,hbτ⟩ := exists_between hτ
  let B := 8*(4*(A+1)+1)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hτ₀ := (zero_lt_one.trans ha).trans hτ
  let ρ (K : ℕ) := B*(K:ℝ)^17/τ^K
  have hρ (K : ℕ) : 0≤ρ K := by dsimp only [ρ]; positivity
  let μ := pathPauliDisorderLaw
  let C (k : ℕ) (v : Fin (k+3)) (l : Fin ⌊a^(k+3)⌋₊) (j : Cell (k+3)) :=
    {ω | (pathPauliDisorderShell ω (k+1)).ofLp∈cellReading v (m k v l) A (ρ (k+3)) j}
  let E (k : ℕ) := ⋃ v, ⋃ l, ⋃ j, C k v l j
  have sum_bound {ι : Type} [Fintype ι] (F : ι→Set PathPauliDisorder) (c : ℝ)
      (h : ∀ i, μ.real (F i)≤c) : μ.real (⋃ i, F i)≤(Fintype.card ι:ℝ)*c := by
    exact (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp))
  have he : ∀ᶠ k : ℕ in atTop, μ.real (E k)≤(b/τ)^(k+3) := by
    filter_upwards [(tendsto_add_atTop_nat 3).eventually (eventually_cell_price ha hab hbτ hB)] with k hk
    let K := k+3
    have hh := sum_bound (fun v => ⋃ l, ⋃ j, C k v l j) _ (fun v =>
      sum_bound (fun l => ⋃ j, C k v l j) _ (fun l =>
        sum_bound (C k v l) (2*ρ K) (fun j => cell_price v _ (hm k v l) A _ (hρ _) j)))
    simp only [Cell,Fintype.card_fin] at hh
    have hcost : μ.real (E k)≤(K:ℝ)*(⌊a^K⌋₊:ℝ)*(8*(K:ℝ)^17+1)*(2*ρ K) := by
      apply hh.trans_eq
      change (K:ℝ)*((⌊a^K⌋₊:ℝ)*(((8*K^17+1:ℕ):ℝ)*(2*ρ K)))=_
      push_cast
      ring
    have hl : (⌊a^K⌋₊:ℝ)≤a^K := Nat.floor_le (pow_nonneg (zero_lt_one.trans ha).le _)
    apply hcost.trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) (by positivity)) (mul_nonneg (by norm_num) (hρ K))).trans hk
  have hs := (summable_nat_add_iff 3).mpr
    (summable_geometric_of_lt_one (div_nonneg ((zero_lt_one.trans ha).trans hab).le hτ₀.le)
      ((div_lt_one hτ₀).mpr hbτ))
  have hsum : Summable (fun k => μ.real (E k)) := by
    apply hs.of_norm_bounded_eventually_nat
    simpa only [Real.norm_of_nonneg measureReal_nonneg] using he
  have hmss : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω∉E k := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top μ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [hmss,late_reading_resolves A hA] with ω hmiss hres
  filter_upwards [hmiss,(tendsto_add_atTop_nat 1).eventually hres] with k hk hr
  intro K h v l t c ht S hS
  by_contra! hfit
  obtain ⟨j,hj⟩ := hr v (m k v l) t c _ (pow_pos hτ₀ K) ht S hS hfit
  exact hk (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨j,hj⟩⟩⟩)

#print axioms gaussian_late_tables
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
