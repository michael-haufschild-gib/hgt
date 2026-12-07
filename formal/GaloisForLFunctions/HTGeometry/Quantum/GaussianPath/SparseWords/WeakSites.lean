import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.LocalMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.Counts.Relative.BernoulliMoment
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualTube
import GaloisForLFunctions.HTGeometry.GaussianDeterminantTubeUpperBound
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sites with two weak field components on a Gaussian chain

A site is weak at radius r when two of its three onsite couplings are
below r in absolute value. For one site this has probability at most 3r²,
and the sites are independent. An exponential moment of the count and the
Borel-Cantelli lemma over the radii 1/j give, on one draw and for every
long prefix of K sites, at most 48 K r² weak sites simultaneously for all
radii with log K ≤ 2 K r².
-/

open Matrix Finset Real Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SparseWords
open SpanningDensity.WeakBondDeficit.Counts
noncomputable section

/-- Rows of three reals with two components below r in absolute value. -/
def weakRows (r : ℝ) : Set (Fin 3 → ℝ) :=
  ⋃ q : Fin 3, Set.pi ((univ.erase q : Finset (Fin 3)) : Set (Fin 3)) fun _ => {y : ℝ | |y| < r}

theorem mem_weakRows {r : ℝ} {x : Fin 3 → ℝ} :
    x ∈ weakRows r ↔ ∃ q : Fin 3, ∀ j : Fin 3, j ≠ q → |x j| < r := by
  constructor
  · intro hx
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hx
    exact ⟨q,fun j hj => hq j (mem_coe.mpr (mem_erase.mpr ⟨hj,mem_univ _⟩))⟩
  · rintro ⟨q,hq⟩
    exact Set.mem_iUnion.mpr ⟨q,fun j hj => hq j (mem_erase.mp (mem_coe.mp hj)).1⟩

private theorem measurableSet_interval (r : ℝ) : MeasurableSet {y : ℝ | |y| < r} :=
  measurableSet_lt measurable_id.abs measurable_const

theorem measurableSet_weakRows (r : ℝ) : MeasurableSet (weakRows r) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.pi (Finset.countable_toSet _)
    fun _ _ => measurableSet_interval r

private theorem densityPeak_le_half : gaussianDensityPeak ≤ 1/2 := by
  unfold gaussianDensityPeak
  have h2 : (2:ℝ) ≤ √(2*π) := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith only [pi_gt_three])
  calc (√(2*π))⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1/2 := by norm_num

/-- A standard Gaussian lies in (-r,r) with probability at most r. -/
private theorem gaussian_interval_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {y : ℝ | |y| < r} ≤ r := by
  have hset : {y : ℝ | |y| < r}=Set.Ioo (-r) r := by
    ext y
    change |y| < r ↔ -r < y ∧ y < r
    exact abs_lt
  have h := gaussianReal_le_densityPeak_smul_volume (Set.Ioo (-r) r)
  rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioo,
    ←ENNReal.ofReal_mul gaussianDensityPeak_pos.le] at h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg gaussianDensityPeak_pos.le (by linarith only [hr]))] at h2
  rw [hset]
  apply h2.trans
  nlinarith only [densityPeak_le_half,hr]

/-- One site is weak at radius r with probability at most 3r². -/
theorem weakRows_mass_le {r : ℝ} (hr : 0 ≤ r) : gaussianOnsiteRowLaw.real (weakRows r) ≤ 3*r^2 := by
  letI : IsProbabilityMeasure gaussianOnsiteRowLaw := by
    unfold gaussianOnsiteRowLaw; infer_instance
  have hbox (q : Fin 3) : gaussianOnsiteRowLaw.real
      (Set.pi ((univ.erase q : Finset (Fin 3)) : Set (Fin 3)) fun _ => {y : ℝ | |y| < r}) ≤ r^2 := by
    have hm : gaussianOnsiteRowLaw
        (Set.pi ((univ.erase q : Finset (Fin 3)) : Set (Fin 3)) fun _ => {y : ℝ | |y| < r}) =
        (gaussianReal 0 1 {y : ℝ | |y| < r})^2 := by
      unfold gaussianOnsiteRowLaw
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_interval r),prod_const,
        card_erase_of_mem (mem_univ q),card_univ,Fintype.card_fin]
    rw [measureReal_def,hm,ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (gaussian_interval_le hr) 2
  calc
    _ ≤ ∑ q : Fin 3, gaussianOnsiteRowLaw.real
        (Set.pi ((univ.erase q : Finset (Fin 3)) : Set (Fin 3)) fun _ => {y : ℝ | |y| < r}) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _q : Fin 3, r^2 := sum_le_sum fun q _ => hbox q
    _ = 3*r^2 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

/-- The weak sites of a prefix are the weak rows of its onsite sample. -/
theorem card_weakSites (ω : PathPauliDisorder) (n : ℕ) (r : ℝ) :
    (weakSites (pathPauliDisorderShell ω n) r).card =
      sampleCount (weakRows r) (fun i : Fin (n+2) => gaussianOnsiteRow ω i.val) := by
  classical
  unfold weakSites sampleCount
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  simp only [mem_filter,mem_univ,true_and,mem_weakRows]
  rfl

theorem weakSites_mono (u : PathShell n) {r ρ : ℝ} (h : r ≤ ρ) : weakSites u r ⊆ weakSites u ρ := by
  classical
  intro s hs
  obtain ⟨q,hq⟩ := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ _,q,fun j hj => (hq j hj).trans_le h⟩

/-- Four times the expected count is exceeded with probability at most
exp(-6r²K). -/
theorem weak_count_tail (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    pathPauliDisorderLaw.real
      {ω | 12*r^2*((n+2:ℕ):ℝ) ≤ ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ)} ≤
      exp (-(6*r^2*((n+2:ℕ):ℝ))) := by
  classical
  letI : IsProbabilityMeasure gaussianOnsiteRowLaw := by
    unfold gaussianOnsiteRowLaw; infer_instance
  let K : ℝ := ((n+2:ℕ):ℝ)
  let v := 12*r^2*K
  let B := weakRows r
  have hB : MeasurableSet B := measurableSet_weakRows r
  let A : Set (Fin (n+2) → Fin 3 → ℝ) := {x | v ≤ 1*(sampleCount B x:ℝ)}
  have hcount : Measurable (fun x : Fin (n+2) → Fin 3 → ℝ => (sampleCount B x:ℝ)) := by
    have calcCount (x : Fin (n+2) → Fin 3 → ℝ) :
        (∑ j, B.indicator (fun _ => (1:ℝ)) (x j))=(sampleCount B x:ℝ) := by
      simp only [sampleCount,Set.indicator_apply,Finset.sum_boole]
    simp_rw [←calcCount]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hB).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_const.mul hcount)
  have hp := measurePreserving_gaussianOnsiteRows (fun i : Fin (n+2) => i.val) Fin.val_injective
  have he := hp.measureReal_preimage hA.nullMeasurableSet
  rw [Measure.infinitePi_eq_pi] at he
  have hset : {ω | 12*r^2*((n+2:ℕ):ℝ) ≤ ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ)} =
      (fun ω (i : Fin (n+2)) => gaussianOnsiteRow ω i.val) ⁻¹' A := by
    ext ω
    change _ ↔ v ≤ 1*(sampleCount B (fun i : Fin (n+2) => gaussianOnsiteRow ω i.val):ℝ)
    rw [one_mul,←card_weakSites]
    exact Iff.rfl
  rw [hset,he]
  have ht : exp v*(Measure.pi fun _ : Fin (n+2) => gaussianOnsiteRowLaw).real A ≤
      (1+(exp 1-1)*gaussianOnsiteRowLaw.real B)^Fintype.card (Fin (n+2)) :=
    count_exponential_tilt (I:=Fin (n+2)) gaussianOnsiteRowLaw B hB 1 v
  have hp3 := weakRows_mass_le hr
  have hmass : 0 ≤ gaussianOnsiteRowLaw.real B := measureReal_nonneg
  have he1 : (1:ℝ) ≤ exp 1-1 := by linarith only [add_one_le_exp (1:ℝ)]
  have he2 : exp 1-1 ≤ 2 := by linarith only [exp_one_lt_three]
  have hbase : 1+(exp 1-1)*gaussianOnsiteRowLaw.real B ≤ exp (6*r^2) := by
    have h1 : (exp 1-1)*gaussianOnsiteRowLaw.real B ≤ 2*(3*r^2) :=
      mul_le_mul he2 hp3 hmass (by norm_num)
    linarith only [h1,add_one_le_exp (6*r^2)]
  have h0 : 0 ≤ 1+(exp 1-1)*gaussianOnsiteRowLaw.real B := by
    nlinarith only [he1,hmass]
  have hpow : (1+(exp 1-1)*gaussianOnsiteRowLaw.real B)^Fintype.card (Fin (n+2)) ≤
      exp (6*r^2*K) := by
    rw [Fintype.card_fin]
    apply (pow_le_pow_left₀ h0 hbase (n+2)).trans_eq
    rw [←exp_nat_mul]
    congr 1
    exact mul_comm _ _
  have hfin := ht.trans hpow
  rw [show -(6*r^2*((n+2:ℕ):ℝ))=6*r^2*K-v by simp only [v,K]; ring,exp_sub,
    le_div_iff₀ (exp_pos _),mul_comm]
  exact hfin

/-- On one draw, every long prefix has at most 48 K r² weak sites, for all
radii r in (0,1] with K r ≥ 1 and log K ≤ 2 K r² at once. -/
theorem gaussian_weak_sites :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 →
      1 ≤ ((n+2:ℕ):ℝ)*r → log ((n+2:ℕ):ℝ) ≤ 2*((n+2:ℕ):ℝ)*r^2 →
      ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ) ≤ 48*((n+2:ℕ):ℝ)*r^2 := by
  classical
  let μ := pathPauliDisorderLaw
  letI : IsProbabilityMeasure μ := by dsimp only [μ,pathPauliDisorderLaw]; infer_instance
  let K (n : ℕ) : ℝ := ((n+2:ℕ):ℝ)
  let ρ (j : ℕ) : ℝ := 1/((j+1:ℕ):ℝ)
  let A (n : ℕ) (j : Fin (n+2)) : Set PathPauliDisorder :=
    {ω | log (K n) ≤ 2*K n*(ρ j.val)^2 ∧
      12*(ρ j.val)^2*K n ≤ ((weakSites (pathPauliDisorderShell ω n) (ρ j.val)).card:ℝ)}
  let E (n : ℕ) := ⋃ j : Fin (n+2), A n j
  have hK (n : ℕ) : 0 < K n := by dsimp only [K]; positivity
  have hρ (j : ℕ) : 0 < ρ j := by dsimp only [ρ]; positivity
  have htail (n : ℕ) (j : Fin (n+2)) : μ.real (A n j) ≤ 1/(K n)^3 := by
    by_cases hb : log (K n) ≤ 2*K n*(ρ j.val)^2
    · have hsub : A n j ⊆ {ω | 12*(ρ j.val)^2*((n+2:ℕ):ℝ) ≤
          ((weakSites (pathPauliDisorderShell ω n) (ρ j.val)).card:ℝ)} := fun ω hω => hω.2
      apply ((measureReal_mono hsub (measure_ne_top _ _)).trans
        (weak_count_tail n (hρ j.val).le)).trans
      have hpow : exp (3*log (K n))=(K n)^3 := calc
        _ = exp (log ((K n)^3)) := by simp only [Real.log_pow,Nat.cast_ofNat]
        _ = _ := Real.exp_log (pow_pos (hK n) 3)
      rw [show 1/(K n)^3=exp (-(3*log (K n))) by rw [exp_neg,hpow,one_div]]
      apply exp_le_exp.mpr
      change -(6*(ρ j.val)^2*K n) ≤ _
      linarith only [hb]
    · have hempty : A n j=∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hw => hb hw.1
      rw [hempty,measureReal_empty]
      exact (div_pos one_pos (pow_pos (hK n) 3)).le
  have hsum : Summable fun n => μ.real (E n) := by
    apply (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun j _ => htail n j).trans _)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (n:ℝ) ≤ K n := by dsimp only [K]; push_cast; linarith only
    have hsq : (n:ℝ)^2 ≤ (K n)^2 := pow_le_pow_left₀ hn'.le hle 2
    calc ((n+2:ℕ):ℝ)*(1/(K n)^3) = 1/(K n)^2 := by
          change K n*(1/(K n)^3)=_
          field_simp
      _ ≤ 1/(n:ℝ)^2 := one_div_le_one_div_of_le (pow_pos hn' 2) hsq
  have hrare : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [hrare] with ω hw
  filter_upwards [hw] with n hn
  intro r hr h1 hKr hlog
  let j := ⌊1/r⌋₊
  have hrec : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using h1)
  have hj : 1 ≤ j := Nat.le_floor (by simpa only [Nat.cast_one] using hrec)
  have hjpos : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hJ₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjN : j ≤ n+2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (one_div_pos.mpr hr).le).trans ((div_le_iff₀ hr).mpr hKr)
  let i : Fin (n+2) := ⟨j-1,by omega⟩
  have he : ρ i.val=1/(j:ℝ) := by
    change 1/((j-1+1:ℕ):ℝ)=_
    rw [Nat.sub_add_cancel hj]
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le (one_div_pos.mpr hr).le)
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (1/r))
  change (j:ℝ)*r ≤ 1 at hl
  change 1 < ((j:ℝ)+1)*r at hu
  have hρr : r ≤ ρ i.val := by
    rw [he]
    exact (le_div_iff₀ hjpos).mpr (by linarith only [hl])
  have hρr' : ρ i.val ≤ 2*r := by
    rw [he]
    exact (div_le_iff₀ hjpos).mpr (by
      linarith only [hu,mul_le_mul_of_nonneg_right hJ₁ hr.le])
  have hnot : ω ∉ A n i := fun hx => hn (Set.mem_iUnion.mpr ⟨i,hx⟩)
  have hcond : log (K n) ≤ 2*K n*(ρ i.val)^2 := by
    have hsq : r^2 ≤ (ρ i.val)^2 := pow_le_pow_left₀ hr.le hρr 2
    exact hlog.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg zero_le_two (hK n).le))
  have hlt : ((weakSites (pathPauliDisorderShell ω n) (ρ i.val)).card:ℝ) <
      12*(ρ i.val)^2*K n := lt_of_not_ge fun hge => hnot ⟨hcond,hge⟩
  have hmono : ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ) ≤
      (weakSites (pathPauliDisorderShell ω n) (ρ i.val)).card :=
    Nat.cast_le.mpr (card_le_card (weakSites_mono _ hρr))
  have hsq2 : (ρ i.val)^2 ≤ (2*r)^2 := pow_le_pow_left₀ (hρ i.val).le hρr' 2
  have hfin := mul_le_mul_of_nonneg_right hsq2 (hK n).le
  change (ρ i.val)^2*((n+2:ℕ):ℝ) ≤ (2*r)^2*((n+2:ℕ):ℝ) at hfin
  change _ < 12*(ρ i.val)^2*((n+2:ℕ):ℝ) at hlt
  nlinarith only [hmono,hlt,hfin]

#print axioms gaussian_weak_sites
end
end GaloisForLFunctions.HTGeometry.SparseWords
