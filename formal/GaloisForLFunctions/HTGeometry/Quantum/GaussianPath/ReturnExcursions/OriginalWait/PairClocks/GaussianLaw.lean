import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.Neighbours
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.PhysicalMarks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncrementClocks.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # Gaussian lower profile of collision counts near a true scalar return -/
open Set Finset MeasureTheory ProbabilityTheory Filter Real
open scoped Topology Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
open SpectralGapMass.Bulk SharpOccupation
open private scaledGap_integral_swapped from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.PhysicalMarks
noncomputable section

private theorem fraction_eq {n : ℕ} (u : PathShell n) (a : ℝ) :
    ((fastPairs u a).card:ℝ)/((2:ℝ)^(n+2))^2 =
      (listLaw (scaledGap u) : Measure ℝ).real (Ioi a) := by
  rw [←integral_indicator_one measurableSet_Ioi,scaledGap_integral_swapped]
  have he (p : (Fin (n+2)→Bool)×(Fin (n+2)→Bool)) : (Ioi a).indicator (1 : ℝ→ℝ) (scaledGap u p.swap)=
      if a<scaledGap u p.swap then 1 else 0 := by
    simp only [Set.indicator,Set.mem_Ioi,Pi.one_apply]
  simp only [he,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Finset.sum_boole,fastPairs,pow_two,div_eq_inv_mul]

/-- The limiting fraction of ordered pairs whose positive energy gap
exceeds a√K is the upper tail of a Gaussian of variance twenty-four. -/
theorem gaussian_fast_pair_fraction :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ a : ℝ, Tendsto
      (fun n => ((fastPairs (pathPauliDisorderShell ω n) a).card:ℝ)/((2:ℝ)^(n+2))^2)
      atTop (𝓝 ((gaussianReal 0 24).real (Ioi a))) := by
  filter_upwards [gaussian_energy_and_gap_laws] with ω hμ a
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 24,inferInstance⟩
  have hnull : (ν : Measure ℝ) (frontier (Ioi a))=0 := by
    rw [frontier_Ioi]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num : (24:NNReal)≠0) (measure_singleton a)
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ.2 (E:=Ioi a) hnull
  have hp := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) _)).comp hm
  change Tendsto (fun n => (listLaw (scaledGap (pathPauliDisorderShell ω n)) : Measure ℝ).real (Ioi a))
    atTop (𝓝 ((gaussianReal 0 24).real (Ioi a))) at hp
  simpa only [fraction_eq] using hp

/-- At every true scalar fit, a common shrinking physical window contains
a Gaussian tail's share of D² distinct spectral collisions. The radius
is 2πr/(a√K). -/
theorem gaussian_scalar_collision_neighbours :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ a>(0:ℝ), ∀ δ>(0:ℝ), ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (i : Fin K→Bool) := -H.2.isHermitian.eigenvalues i/(2*π)
      ∀ e∈Ioo (0:ℝ) (sqrt 2), let R := 2*π*physicalArc e/(a*sqrt (K:ℝ))
        ∀ t>R, t∈SharpOccupation.visitSet H 0 e →
          (gaussianReal 0 24).real (Ioi a)-δ < ((neighbours w t R).card:ℝ)/((2:ℝ)^K)^2 := by
  filter_upwards [gaussian_fast_pair_fraction,gaussian_path_all_prefixes_maximally_projective] with ω hcount hE
  intro a ha δ hδ
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((hcount a).eventually_const_lt (sub_lt_self _ hδ))] with k hk
  intro K H w e he R t ht hvisit
  let u := pathPauliDisorderShell ω (k+1)
  let E := fun i => -H.2.isHermitian.eigenvalues i
  let s := sqrt (K:ℝ)
  have hs : 0<s := by dsimp only [s,K]; positivity
  have hprod := mul_pos ha hs
  have hr := (physicalArc_spec he.1 he.2).1.1
  have hR : 0<R := div_pos (mul_pos two_pi_pos hr) hprod
  have hS := fast_pair_count E (maximallyProjectiveEnergy_neg (hE k)) (fastPairs u a) hr.le hR.le ht
    ((physical_visit H he.1 he.2 t).mpr hvisit) (by
      intro p hp
      have hh := (mem_filter.mp hp).2
      change a < H.2.isHermitian.eigenvalues p.2/s-H.2.isHermitian.eigenvalues p.1/s at hh
      rw [←sub_div] at hh
      have hgap : a*s<E p.1-E p.2 := (lt_div_iff₀ hs).mp hh |>.trans_eq (by dsimp only [E]; ring)
      have hgw : 0<w p.1-w p.2 := by
        change 0<E p.1/(2*π)-E p.2/(2*π)
        rw [←sub_div]; exact div_pos (hprod.trans hgap) two_pi_pos
      refine ⟨sub_pos.mp hgw,?_⟩
      change physicalArc e≤(2*π*physicalArc e/(a*s))*(E p.1/(2*π)-E p.2/(2*π))
      rw [←sub_div,div_mul_div_comm]
      apply (le_div_iff₀ (mul_pos hprod two_pi_pos)).mpr
      linarith only [mul_le_mul_of_nonneg_left hgap.le (mul_pos two_pi_pos hr).le])
  exact hk.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))

#print axioms gaussian_scalar_collision_neighbours

/-- The first scalar fit selected from the original crossing itself has
the same lower count in radius 2πr/√K, at every subsemicircle tolerance. -/
theorem gaussian_original_collision_neighbours :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ δ>(0:ℝ), ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (i : Fin K→Bool) := -H.2.isHermitian.eigenvalues i/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ e∈Ioo (0:ℝ) (sqrt 2), let v := PrecisionReturns.firstVisit H σ 0 e
          let R := 2*π*physicalArc e/sqrt (K:ℝ)
          (gaussianReal 0 24).real (Ioi 1)-δ < ((neighbours w v R).card:ℝ)/((2:ℝ)^K)^2 := by
  obtain ⟨_,hc⟩ := IncrementClocks.gaussian_path_first_crossing_near_dimension_wait
  filter_upwards [hc,gaussian_scalar_collision_neighbours] with ω hω hcount
  intro δ hδ
  filter_upwards [hω,hcount 1 one_pos δ hδ,eventually_ge_atTop 16] with k hk hnear hlarge
  intro K H w P
  obtain ⟨σ,hσ,_,he,ht,_,_⟩ := hk
  have hone : (1:ℝ)≤IncrementClocks.crossingWidth K := one_le_pow₀ (by norm_num)
  have h₁ := hone.trans_lt hσ
  refine ⟨σ,zero_lt_one.trans h₁,he,ht,?_⟩
  intro e he v R
  have hK : (16:ℝ)≤K := by exact_mod_cast (show 16≤K by dsimp only [K]; omega)
  have hs : (4:ℝ) ≤ sqrt (K:ℝ) := (Real.le_sqrt (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg K)).mpr
    (by linarith only [hK])
  have harc := (physicalArc_spec he.1 he.2).1.2
  have hpi := mul_lt_mul_of_pos_left harc two_pi_pos
  have hR : R<1 := (div_lt_one (by positivity)).mpr (by linarith only [hpi,pi_lt_four,hs])
  have hv := (PrecisionReturns.firstVisit_isLeast H σ 0 he.1).1
  simpa only [one_mul] using hnear e he v (by simpa only [one_mul] using (hR.trans (h₁.trans_le hv.1))) hv.2

#print axioms gaussian_original_collision_neighbours
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
