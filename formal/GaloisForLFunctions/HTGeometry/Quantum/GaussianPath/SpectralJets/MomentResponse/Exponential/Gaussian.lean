import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Sections
import GaloisForLFunctions.HTGeometry.LogLinearTailIntegral

/-! # Simultaneous spectral sections for a range of moment orders -/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
open FiniteDates Dephasing.PairedFields
noncomputable section

private theorem base_price {n d : ℕ} (hd : d ≤ n+2) :
    ∃ j : Fin d → Fin (n+2), (fieldLaw n).real
      {h | ¬largeAt n j (fun i => h (pathCoeffEquiv n i))} ≤ 2*(1/((n+2:ℕ):ℝ)^2) := by
  obtain ⟨j,hj⟩ := minor_price hd
  refine ⟨j,?_⟩
  let F := fun x : Coeff n => fun i => x (pathCoeffEquiv n i)
  have hF : MeasurePreserving F (fieldLaw n)
      (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1) := by
    let e := (pathCoeffEquiv n).symm
    have hp := measurePreserving_piCongrLeft (fun _ : Coordinates (n+2) => gaussianReal 0 1) e
    convert hp using 1
    funext x i
    obtain ⟨l,rfl⟩ := e.surjective i
    simp only [F,MeasurableEquiv.piCongrLeft_apply_apply,e,Equiv.apply_symm_apply]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (Measure.le_map_apply (μ:=fieldLaw n) hF.measurable.aemeasurable
    {x | ¬largeAt n j x}).trans
  rw [hF.map_eq]
  exact hj

theorem section_price {k d : ℕ} (hd : 3 ≤ d) (he : d ≤ k+3) (hD : 2^(k+3) ≤ (k+3)^d) :
    (fieldLaw (k+1)).real (rejected (k+1) d (radius (k+3) d^19)) ≤
      150*(1/((k+3:ℕ):ℝ)^2) := by
  let n := k+1
  let K := n+2
  have hK : 3 ≤ K := by unfold K n; omega
  have hp : 0 < K := by omega
  obtain ⟨j,hj⟩ := base_price (n:=n) he
  let B₀ := {h | ¬regular n h}
  let B₁ := {h : Coeff n | ¬largeAt n j (fun i => h (pathCoeffEquiv n i))}
  let R := rejected n d (radius K d^19)
  have hr := radius_pos hp d
  have hε : 0 < radius K d^19/(K:ℝ)^2 := by positivity
  have h := rotated_price R (B₀ ∪ B₁) (rejected_measurable ..) hr
    (radius_le (by omega) _) hε (by positivity : 0 ≤ 1/(K:ℝ)^2)
    (rotation_cost hK hd hD (field_count n)) (fun _ ha x hx => slice_bound hd he hD j ha x
      (not_not.mp fun h => hx (Or.inl h)) (not_not.mp fun h => hx (Or.inr h)))
  have hb := (measureReal_union_le (μ:=fieldLaw n) B₀ B₁).trans (add_le_add (regular_price k) hj)
  apply h.trans ((add_le_add (add_le_add hb le_rfl) le_rfl).trans ?_)
  change 146*(1/(K:ℝ)^2) + 2*(1/(K:ℝ)^2) + 1/(K:ℝ)^2 + 1/(K:ℝ)^2 ≤ 150*(1/(K:ℝ)^2)
  exact le_of_eq (by ring)

/-- One test for each multiple of the shortest order, capping at K. -/
def tier (K j : ℕ) := min K (depth K*(j+1))

theorem tier_bounds {K : ℕ} (hK : 4 ≤ K) (j : ℕ) :
    depth K ≤ tier K j ∧ tier K j ≤ K ∧ 2^K ≤ K^tier K j := by
  obtain ⟨h,h',_⟩ := depth_bounds hK
  have ht : depth K ≤ tier K j := le_min h (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨ht,min_le_left ..,h'.trans (Nat.pow_le_pow_right (by omega) ht)⟩

private theorem log_cost (K : ℕ) (h : 0 < K) :
    (Nat.log 2 K:ℝ) * (150*(1/(K:ℝ)^2)) ≤
      150/Real.log 2 * (Real.log K/(K:ℝ)^2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : (2:ℝ)^(Nat.log 2 K) ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have hl := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hl
  apply le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr hl) (by positivity))
  exact le_of_eq (by ring)

/-- The same realization works for all levels of the list. The union
cost grows only with the binary logarithm of the register length. -/
theorem gaussian_tiers : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
    let K := k+3
    let H := isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))
    ∀ j < Nat.log 2 K, rich (tier K j) H.isHermitian.eigenvalues (radius K (tier K j)^19) := by
  let F k j := (fun ω l => pathPauliDisorderShell ω (k+1) l) ⁻¹'
    rejected (k+1) (tier (k+3) j) (radius (k+3) (tier (k+3) j)^19)
  let B k := ⋃ j ∈ Finset.range (Nat.log 2 (k+3)), F k j
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hprice : ∀ᶠ k : ℕ in atTop, pathPauliDisorderLaw (B k) ≤
      ENNReal.ofReal (150/Real.log 2 * (Real.log (k+3:ℕ)/((k+3:ℕ):ℝ)^2)) := by
    filter_upwards [(tendsto_add_atTop_nat 3).eventually (depth_large.eventually
      (eventually_ge_atTop 3)),eventually_ge_atTop 1] with k hk h₁
    have hm (j) : pathPauliDisorderLaw.real (F k j) ≤ 150*(1/((k+3:ℕ):ℝ)^2) := by
      obtain ⟨ha,hb,hc⟩ := tier_bounds (by omega : 4 ≤ k+3) j
      exact ((BlockDilations.prefix_measure (k+1)).measureReal_preimage
        (rejected_measurable _ _ _).nullMeasurableSet).trans_le (section_price (hk.trans ha) hb hc)
    apply (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    apply ENNReal.ofReal_le_ofReal
    change pathPauliDisorderLaw.real (B k) ≤ _
    apply (measureReal_biUnion_finset_le _ (F k)).trans
    apply (Finset.sum_le_sum (fun j _ => hm j)).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact log_cost (k+3) (by omega)
  obtain ⟨N,hbound⟩ := eventually_atTop.1 hprice
  let A k := if N ≤ k then B k else ∅
  have hm (k : ℕ) : pathPauliDisorderLaw (A k) ≤
      ENNReal.ofReal (150/Real.log 2 * (Real.log (k+3:ℕ)/((k+3:ℕ):ℝ)^2)) := by
    by_cases h : N ≤ k
    · simpa only [A,if_pos h] using hbound k h
    · rw [show A k = ∅ by simp only [A,if_neg h],measure_empty]
      exact bot_le
  have hs := (summable_nat_add_iff 3).mpr (summable_logLin_div_sq.mul_left (150/Real.log 2))
  have hav : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ A k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm)
  filter_upwards [hav] with ω hw
  filter_upwards [hw,eventually_ge_atTop N] with k hk hn K H j hj
  by_contra h
  apply hk
  rw [show A k = B k by simp only [A,if_pos hn]]
  exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,h⟩

#print axioms section_price
#print axioms gaussian_tiers
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
