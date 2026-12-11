import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.BudgetPacking
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance

/-! # Sharp gate-budget occupation exponent on actual spectral collisions -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open ReturnExcursions.OriginalWait.PrecisionResponse SharpOccupation

/-- Fraction of distinct positive collision dates with an affordable circuit. -/
def budgetFraction {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε T : ℝ) : ℝ :=
  let F := collisionDates (fun i => -H.2.isHermitian.eigenvalues i/(2*Real.pi)) T
  ((F.filter (fun t => t∈visitSet H s ε)).card:ℝ)/F.card

private theorem sample_bound {K : ℕ} [Nontrivial (Fin K→Bool)]
    (H : selfAdjoint (Register K)) (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    {δ : ℝ} (hδ : δ∈Ioc (0:ℝ) 1) :
    let E := fun i => -H.2.isHermitian.eigenvalues i
    let h := δ/(4*pairTurnRate E)
    ∀ᶠ T : ℝ in atTop, ∀ s ε, budgetFraction H s ε T ≤
      (32/δ)*((2:ℝ)^K)^2*visitFraction H s (ε+δ) 0 (T+h) := by
  intro E h
  let R := pairTurnRate E
  let w := fun i => E i/(2*Real.pi)
  have hmax := maximallyProjectiveEnergy_neg hi
  have hr : 0<R := pair_rate_pos E hmax
  have hh : 0<h := div_pos hδ.1 (by positivity)
  have hd := (collision_rate E hmax).eventually_const_lt (half_lt_self hr)
  filter_upwards [hd,eventually_ge_atTop h] with T hcount hT s ε
  let F := collisionDates w T
  let C : ℝ := F.card
  let A : ℝ := (F.filter (fun t => t∈visitSet H s ε)).card
  let V := volume.real (visitSet H s (ε+δ)∩Icc 0 (T+h))
  let q := visitFraction H s (ε+δ) 0 (T+h)
  let D := (2:ℝ)^K
  have ht := hh.trans_le hT
  change R/2<C/T at hcount
  have hc := (lt_div_iff₀ ht).mp hcount
  have hc' : 0<C := (mul_pos (half_pos hr) ht).trans hc
  have hrt : R*(T+h)≤4*C := by linarith only [hc,mul_le_mul_of_nonneg_left hT hr.le]
  have hth : 0<T+h := add_pos ht hh
  have hq : q=V/(T+h) := by simp only [q,visitFraction,sub_zero]; rfl
  have hq' : 0≤q := hq ▸ div_nonneg measureReal_nonneg hth.le
  have he : V=q*(T+h) := hq ▸ (div_mul_cancel₀ V hth.ne').symm
  have hp := collision_packing H hi s ε hδ ht.le
  change A*(δ/8)≤D^2*R*V at hp
  have hap : A*(δ/8)≤D^2*q*(4*C) := calc
    _ ≤ D^2*R*V := hp
    _ = D^2*q*(R*(T+h)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrt (mul_nonneg (sq_nonneg _) hq')
  change A/C≤(32/δ)*D^2*q
  apply (div_le_iff₀ hc').mpr
  calc
    _ ≤ D^2*q*(4*C)/(δ/8) := (le_div_iff₀ (div_pos hδ.1 (by norm_num))).mpr hap
    _ = _ := by field_simp; ring

private theorem absorb_square {a b : ℝ} (ha : 0<a) (hb : a<b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^2*a^n < b^n := by
  have hpos := ha.trans hb
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg ha.le hpos.le) ((div_lt_one hpos).mpr hb)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  change C*((n:ℝ)^2*(a/b)^n)<1 at hn
  rwa [div_pow,←mul_div_assoc,←mul_div_assoc,div_lt_one (pow_pos hpos _),←mul_assoc] at hn

private theorem slightly_larger {ε b : ℝ} (he : ε∈Ioo (0:ℝ) (Real.sqrt 2)) (hb : physicalArc ε<b) :
    ∃ f, ε<f ∧ f-ε≤1 ∧ f∈Ioo (0:ℝ) (Real.sqrt 2) ∧ physicalArc f<b := by
  have hc : Continuous physicalArc := by unfold physicalArc; fun_prop
  have hlim : Tendsto physicalArc (𝓝[>] ε) (𝓝 (physicalArc ε)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : ε < min (ε+1) (Real.sqrt 2) := lt_min (lt_add_one _) he.2
  have hwin : ∀ᶠ z in 𝓝[>] ε, z∈Ioo ε (min (ε+1) (Real.sqrt 2)) := Ioo_mem_nhdsGT hm
  obtain ⟨f,hf,hb'⟩ := (hwin.and (hlim.eventually_lt_const hb)).exists
  exact ⟨f,hf.1,by linarith only [hf.2.trans_le (min_le_left _ _)],
    ⟨he.1.trans hf.1,hf.2.trans_le (min_le_right _ _)⟩,hb'⟩

private theorem zero_mono {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε T : ℝ) :
    budgetFraction H 0 ε T≤budgetFraction H s ε T := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro t ht
  obtain ⟨hf,c,hc,C,hC,ha⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hf,c,hc,C,hC.trans (Nat.zero_le _),ha⟩

/-- On a single frozen Gaussian path, all subcritical budgets have the same
limiting affordability exponent on distinct positive collisions as ordinary time. -/
theorem gaussian_collision_budget_exponent :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ s : ℕ→ℕ, subcriticalBudget s →
      ∀ ε∈Ioo (0:ℝ) (Real.sqrt 2), ∀ l b : ℝ, 0<l → l<physicalArc ε → physicalArc ε<b →
      ∀ᶠ k : ℕ in atTop, let K := k+3
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ᶠ T : ℝ in atTop, ∀ j ≤ s K, l^(2^K:ℕ)<budgetFraction H j ε T ∧
          budgetFraction H j ε T<b^(2^K:ℕ) := by
  filter_upwards [gaussian_physical_return_rates,gaussian_affordable_collision_fraction,
    gaussian_path_all_prefixes_maximally_projective] with ω ho hzero hspec s hs ε he l b hl hlx hxb
  obtain ⟨c,hc,hb⟩ := exists_between hxb
  obtain ⟨f,hef,hf₁,hf,hfc⟩ := slightly_larger he hc
  let δ := f-ε
  have hδ : δ∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hef,hf₁⟩
  have hx := (physicalArc_spec he.1 he.2).1
  have hf₀ := (physicalArc_spec hf.1 hf.2).1.1
  have hdim : Tendsto (fun k : ℕ => (2:ℕ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (Filter.tendsto_add_atTop_nat 3)
  have hp := hdim.eventually (absorb_square (hx.1.trans hc) hb (32/δ))
  filter_upwards [hp,ho s hs f hf (physicalArc f/2) c (half_pos hf₀) (half_lt_self hf₀) hfc] with k hk ho'
  intro K H
  let D := (2:ℕ)^K
  have hD : 2≤D := (by norm_num : 2≤(2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega))
  let x := physicalArc ε
  have hlower : l^D < ((D-1:ℕ):ℝ)*x^(D-2) := calc
    _ < x^D := pow_lt_pow_left₀ hlx hl.le (by omega)
    _ ≤ x^(D-2) := pow_le_pow_of_le_one hx.1.le (by linarith only [hx.2]) (Nat.sub_le ..)
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hx.1.le _) (by exact_mod_cast (by omega : 1≤D-1))
  have hlo := (hzero k ε he).eventually_const_lt hlower
  let E := fun i => -H.2.isHermitian.eigenvalues i
  let h := δ/(4*pairTurnRate E)
  have hpack := sample_bound H (hspec k) hδ
  have hobs := ((ho' (s K) le_rfl 0).1)
  have huv := (tendsto_atTop_add_const_right atTop h tendsto_id).eventually hobs
  filter_upwards [hlo,hpack,huv,eventually_ge_atTop (-h)] with T ht hpk hvisit hT j hj
  constructor
  · exact ht.trans_le (zero_mono H j ε T)
  · have hv := (visitFraction_mono H hj f 0 (T+h) (by linarith only [hT])).trans_lt hvisit.2
    have heq : ε+δ=f := by dsimp only [δ]; ring
    have hu := hpk j ε
    change budgetFraction H j ε T≤(32/δ)*((2:ℝ)^K)^2*visitFraction H j (ε+δ) 0 (T+h) at hu
    rw [heq] at hu
    have hpos : 0≤(32/δ)*((2:ℝ)^K)^2 := mul_nonneg (div_nonneg (by norm_num) hδ.1.le) (sq_nonneg _)
    apply (hu.trans (mul_le_mul_of_nonneg_left hv.le hpos)).trans_lt
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hk

/-- At fixed error 1/10 even a positive Hilbert-scale budget fits only an
exponentially small fraction of the actual phase-degeneracy dates. -/
theorem gaussian_collision_eighth_budget :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ᶠ T : ℝ in atTop, ∀ j≤2^K/(8*(K+1)), budgetFraction H j (1/10) T < (9/10:ℝ)^(2^K:ℕ) := by
  filter_upwards [gaussian_eighth_budget_occupation,gaussian_path_all_prefixes_maximally_projective] with ω ho hs
  have hdim : Tendsto (fun k : ℕ => (2:ℕ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (Filter.tendsto_add_atTop_nat 3)
  have hm := hdim.eventually (absorb_square (by norm_num : 0<(4/5:ℝ)) (by norm_num : (4/5:ℝ)<9/10) 1280)
  filter_upwards [ho,hm] with k hobs hm
  intro K H
  let E := fun i => -H.2.isHermitian.eigenvalues i
  let h := (1/40:ℝ)/(4*pairTurnRate E)
  have hδ : (1/40:ℝ)∈Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have hpack := sample_bound H (hs k) hδ
  have hv := (tendsto_atTop_add_const_right atTop h tendsto_id).eventually (hobs 0)
  filter_upwards [hpack,hv] with T hp hvisit j hj
  have hcap := hp j (1/10)
  change budgetFraction H j (1/10) T≤(32/(1/40:ℝ))*((2:ℝ)^K)^2*visitFraction H j (1/10+1/40) 0 (T+h) at hcap
  rw [show (1/10+1/40:ℝ)=1/8 by norm_num,show (32/(1/40):ℝ)=1280 by norm_num] at hcap
  apply (hcap.trans (mul_le_mul_of_nonneg_left (hvisit j hj).le (by positivity))).trans_lt
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hm

#print axioms gaussian_collision_budget_exponent
#print axioms gaussian_collision_eighth_budget
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
