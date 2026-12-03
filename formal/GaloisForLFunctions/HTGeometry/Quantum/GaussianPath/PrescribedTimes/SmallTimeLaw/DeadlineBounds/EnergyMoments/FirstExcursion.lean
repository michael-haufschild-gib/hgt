import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.PhysicalBand

/-! # Early robust onset and a long first excursion from one finite record -/

open MeasureTheory Set Filter Real Topology
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
open ShortWindows
open private prefix_bounds from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.PhysicalBand
open private prefix_dimension from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.OriginalWait
open private crossingTimes crossing_least from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin
noncomputable section

/-- The actual near-Hilbert-budget crossing occurs by age `R` and the subsequent
first visit of budget `s` takes more than `T` additional time units. -/
def excursion (k s : ℕ) (R T : ℝ) : Set (PrefixIndex (k+1) → ℝ) :=
  let P := nearHilbertContinuousCircuitBudget (k+3)
  {x | crossingOrigin (k+1) P (9/80) x∈Ioc 0 R ∧ T<crossingWait (k+1) P s x}

private theorem measurable_excursion (k s : ℕ) (R T : ℝ) : MeasurableSet (excursion k s R T) :=
  ((measurable_crossingOrigin ..) measurableSet_Ioc).inter (measurableSet_lt measurable_const (measurable_crossingWait ..))

/-- The event can be checked entirely from the circuit distances up to age `R+T`
when both horizons are positive. A prefix that never reaches the crossing fails the test. -/
theorem excursion_iff_record (k s : ℕ) (R T : ℝ) (x : PrefixIndex (k+1) → ℝ) :
    let n := k+1
    let P := nearHilbertContinuousCircuitBudget (k+3)
    x∈excursion k s R T ↔ ∃ t ∈ Ioc (0:ℝ) R, 9/80 ≤ pathGateDistance n P x t ∧
      (∀ u∈Ico 0 t, pathGateDistance n P x u<9/80) ∧
      ∀ u∈Icc t (t+T), 1/10<pathGateDistance n s x u := by
  intro n P
  let o := crossingOrigin n P (9/80) x
  let S := crossingTimes n P (9/80) x
  change (o∈Ioc 0 R ∧ T<crossingWait n P s x) ↔ _
  constructor
  · rintro ⟨ho,hΔ⟩
    have hs : S.Nonempty := by
      by_contra hh
      have hz : o=0 := by
        change sInf S=0
        rw [Set.not_nonempty_iff_eq_empty.mp hh,Real.sInf_empty]
      exact ho.1.ne' hz
    have h := crossing_least hs
    refine ⟨o,ho,h.1.2,fun u hu => lt_of_not_ge (fun hd => hu.2.not_ge (h.2 ⟨hu.1,hd⟩)),?_⟩
    intro u hu
    exact lt_of_not_ge (fun hd => hΔ.not_ge ((crossingWait_le_iff ..).mpr ⟨u,hu,hd⟩))
  · rintro ⟨t,ht,hit,before,after⟩
    have hs : t∈S := ⟨ht.1.le,hit⟩
    have h := crossing_least (show S.Nonempty from ⟨t,hs⟩)
    have he : o=t := le_antisymm (h.2 hs) (le_of_not_gt fun hlt =>
      (before o ⟨h.1.1,hlt⟩).not_ge h.1.2)
    refine ⟨he ▸ ht,lt_of_not_ge ?_⟩
    intro hw
    obtain ⟨u,hu,hd⟩ := (crossingWait_le_iff ..).mp hw
    change u∈Icc o (o+T) at hu
    rw [he] at hu
    exact (after u hu).not_ge hd

private theorem excursion_dilate (k s : ℕ) (R : ℝ) {T : ℝ} (ht : 0<T)
    (x : PrefixIndex (k+1) → ℝ) :
    T • x∈excursion k s (R/T) 1 ↔ x∈excursion k s R T := by
  let P := nearHilbertContinuousCircuitBudget (k+3)
  let o := crossingOrigin (k+1) P (9/80)
  let f := crossingWait (k+1) P s
  have ho : T*o (T • x)=o x := smul_crossingOrigin (k+1) P (9/80) ht x
  have hf : T*f (T • x)=f x := smul_crossingWait (k+1) P s ht x
  change (o (T • x)∈Ioc 0 (R/T) ∧ 1<f (T • x)) ↔ o x∈Ioc 0 R ∧ T<f x
  rw [←ho,←hf]
  have h₁ : 0<T*o (T • x) ↔ 0<o (T • x) := mul_pos_iff_of_pos_left ht
  have h₂ : o (T • x)≤R/T ↔ T*o (T • x)≤R := by rw [le_div_iff₀ ht,mul_comm]
  have h₃ : 1<f (T • x) ↔ T<T*f (T • x) := by
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ ht (b:=1) (c:=f (T • x))).symm
  simp only [mem_Ioc,h₁,h₂,h₃]

/-- For specified onset and wait scales the physical joint probability is bounded
by positive energy moments of a single record. For `0 < R ≤ T` the record ends
by age two, including the search for the original crossing. -/
theorem gaussian_first_excursion_energy_band (k s : ℕ) (R : ℝ) {T : ℝ} (hT : 2≤T) :
    let m := Fintype.card (ChainLabel (k+3))
    let p := pathPauliDisorderLaw.real (prefixPoint k ⁻¹' excursion k s R T)
    let b := band (excursion k s (R/T) 1) T
    0≤b ∧ p-b∈Icc 0 ((3/4:ℝ)^m+(20/21:ℝ)^m) := by
  have ht : 0<T := by linarith only [hT]
  simpa only [Set.preimage,excursion_dilate k s R ht] using
    prefix_bounds k _ (measurable_excursion k s (R/T) 1) hT

/-- With onset deadline `2^K` and elapsed deadline `2^(2^K)`, the positive
finite-record statistic tends to one exactly when the joint physical probability
does. Its additive error on the nested prefixes is summable. -/
theorem gaussian_exponential_onset_long_wait_criterion (s : ℕ → ℕ) :
    let R (k : ℕ) : ℝ := 2^(k+3)
    let T (k : ℕ) : ℝ := 2^(2^(k+3):ℕ)
    let p (k : ℕ) := pathPauliDisorderLaw.real (prefixPoint k ⁻¹' excursion k (s k) (R k) (T k))
    let b (k : ℕ) := band (excursion k (s k) (R k/T k) 1) (T k)
    (∀ k, R k/T k+1≤2) ∧ Summable (fun k => p k-b k) ∧
      (Tendsto p atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 1)) := by
  intro R T p b
  have hT (k : ℕ) : 2≤T k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show 1≤2^(k+3) from Nat.two_pow_pos _)
  have hgeom (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) := summable_geometric_of_lt_one hc.1.le hc.2
  have herr : Summable (fun k => p k-b k) := by
    apply ((hgeom (3/4) (by constructor <;> norm_num)).add
      (hgeom (20/21) (by constructor <;> norm_num))).of_norm_bounded_eventually_nat
    filter_upwards with k
    have h := (gaussian_first_excursion_energy_band k (s k) (R k) (hT k)).2
    rw [Real.norm_of_nonneg h.1]
    exact h.2.trans (add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) (prefix_dimension k))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (prefix_dimension k)))
  refine ⟨fun k => ?_,herr,⟨fun hp => ?_,fun hb => ?_⟩⟩
  · have hR : R k≤T k := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k+3<2^(k+3) from Nat.lt_two_pow_self).le
    have h := (div_le_one (by linarith only [hT k] : 0<T k)).mpr hR
    linarith only [h]
  · simpa only [sub_sub_cancel,sub_zero] using hp.sub herr.tendsto_atTop_zero
  · simpa only [sub_add_cancel,zero_add] using herr.tendsto_atTop_zero.add hb

#print axioms gaussian_exponential_onset_long_wait_criterion
#print axioms excursion_iff_record
#print axioms gaussian_first_excursion_energy_band
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
