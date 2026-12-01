import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalValuationUniqueness

/-! The spectral norm determines the unique extension of the valuation to an algebraic field. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Topology Filter Polynomial

section Integral

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
  [ValuativeExtension K L]

theorem valuation_le_one_of_aeval_eq_zero {p : K[X]} (hp : p.Monic)
    (hc : ∀ n, valuation K (p.coeff n) ≤ 1) {y : L} (hy : aeval y p = 0) : valuation L y ≤ 1 := by
  by_contra h
  push Not at h
  set d := p.natDegree
  have hsum : aeval y p = y ^ d + ∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * y ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm]
    simp only [Algebra.smul_def]
    rfl
  rw [hsum, add_eq_zero_iff_eq_neg] at hy
  have hy0 : valuation L y ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
  have hlt : valuation L (∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * y ^ i) <
      valuation L y ^ d := by
    refine Valuation.map_sum_lt _ hy0 fun i hi ↦ ?_
    rw [map_mul, map_pow]
    have hci : valuation L (algebraMap K L (p.coeff i)) ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff (valuation K) (valuation L) _).mpr (hc i)
    calc valuation L (algebraMap K L (p.coeff i)) * valuation L y ^ i
        ≤ 1 * valuation L y ^ i := mul_le_mul_left hci _
      _ = valuation L y ^ i := one_mul _
      _ < valuation L y ^ d := pow_lt_pow_right₀ h (Finset.mem_range.mp hi)
  rw [← map_pow, hy, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end Integral

section Spectral

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

variable {K L}

theorem valuation_le_one_of_spectralNorm_le_one [ValuativeRel L] [ValuativeExtension K L] {y : L}
    (h : letI := normedField K; spectralNorm K L y ≤ 1) : valuation L y ≤ 1 := by
  let := normedField K
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hc := (spectralValue_le_one_iff (minpoly.monic hint)).mp h
  refine valuation_le_one_of_aeval_eq_zero (minpoly.monic hint) (fun n ↦ ?_) (minpoly.aeval K y)
  have h1 : ‖(minpoly K y).coeff n‖ ≤ ‖(1 : K)‖ := by rw [norm_one]; exact hc n
  rw [normedField_norm_le_norm_iff, (valuation K).vle_iff_le, map_one] at h1
  exact h1

theorem valuation_lt_one_iff_spectralNorm_lt_one [ValuativeRel L] [ValuativeExtension K L] (x : L) :
    valuation L x < 1 ↔ (letI := normedField K; spectralNorm K L x < 1) := by
  let := normedField K
  let := spectralNormedField K L
  change valuation L x < 1 ↔ ‖x‖ < 1
  constructor
  · intro hx
    by_contra hn
    push Not at hn
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hn
      exact absurd hn (by norm_num)
    have hinv : valuation L x⁻¹ ≤ 1 := by
      refine valuation_le_one_of_spectralNorm_le_one (K := K) ?_
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hn
    rw [map_inv₀] at hinv
    have hv0 : valuation L x ≠ 0 := by simpa using hx0
    have := mul_le_mul_right hinv (valuation L x)
    rw [mul_inv_cancel₀ hv0, mul_one] at this
    exact absurd hx this.not_gt
  · intro hx
    obtain ⟨a, ha0, ha1⟩ := NormedField.exists_norm_lt_one K
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha0 hx
    have ha : a ≠ 0 := norm_pos_iff.mp ha0
    have hna : algebraMap K L a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    have hnorm : ‖algebraMap K L a‖ = ‖a‖ := spectralNormedField_norm_algebraMap K L a

    set u := x ^ n * (algebraMap K L a)⁻¹ with hu
    have hu1 : valuation L u ≤ 1 := by
      refine valuation_le_one_of_spectralNorm_le_one (K := K) ?_
      change ‖u‖ ≤ 1
      rw [hu, norm_mul, norm_inv, norm_pow, hnorm]
      exact mul_inv_le_one_of_le₀ hn.le (norm_nonneg _)
    have hva : valuation L (algebraMap K L a) < 1 := by
      refine (Valuation.HasExtension.val_map_lt_one_iff (valuation K) (valuation L) a).mpr ?_
      have : ¬ ‖(1 : K)‖ ≤ ‖a‖ := by rw [norm_one]; exact not_le.mpr ha1
      rw [normedField_norm_le_norm_iff, (valuation K).vle_iff_le, map_one] at this
      exact not_le.mp this
    have hxn : x ^ n = u * algebraMap K L a := by
      rw [hu, mul_assoc, inv_mul_cancel₀ hna, mul_one]
    have hpow : valuation L x ^ n < 1 := by
      rw [← map_pow, hxn, map_mul]
      calc valuation L u * valuation L (algebraMap K L a)
          ≤ 1 * valuation L (algebraMap K L a) := mul_le_mul_left hu1 _
        _ < 1 := by rw [one_mul]; exact hva
    by_contra h
    exact (one_le_pow₀ (not_lt.mp h)).not_gt hpow

theorem vle_iff_spectralNorm_le [ValuativeRel L] [ValuativeExtension K L] (x y : L) :
    x ≤ᵥ y ↔ (letI := normedField K; spectralNorm K L x ≤ spectralNorm K L y) := by
  let := normedField K
  let := spectralNormedField K L
  change x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, norm_nonneg, iff_true]
    exact ValuativeRel.zero_vle y
  · rw [vle_iff_not_valuation_div_lt_one hx, valuation_lt_one_iff_spectralNorm_lt_one (K := K)]
    change ¬ ‖y / x‖ < 1 ↔ _
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hx), not_lt]

variable (K) in

theorem valuativeRel_eq_of_isAlgebraic {v₁ v₂ : ValuativeRel L}
    (e₁ : @ValuativeExtension K L _ _ _ v₁ _) (e₂ : @ValuativeExtension K L _ _ _ v₂ _) :
    v₁ = v₂ := by
  ext x y
  exact (@vle_iff_spectralNorm_le K _ _ _ _ L _ _ _ v₁ e₁ x y).trans
    (@vle_iff_spectralNorm_le K _ _ _ _ L _ _ _ v₂ e₂ x y).symm

theorem valuation_algEquiv_apply_of_isAlgebraic [ValuativeRel L] [ValuativeExtension K L]
    (σ : L ≃ₐ[K] L) (x : L) : valuation L (σ x) = valuation L x := by
  let := normedField K
  have h : spectralNorm K L (σ x) = spectralNorm K L x := (spectralNorm_eq_of_equiv σ x).symm
  refine le_antisymm ?_ ?_
  · rw [← (valuation L).vle_iff_le, vle_iff_spectralNorm_le (K := K), h]
  · rw [← (valuation L).vle_iff_le, vle_iff_spectralNorm_le (K := K), h]

end Spectral

section Existence

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

@[instance_reducible]
def algebraicValuativeRel : ValuativeRel L :=
  letI := spectralNormedField K L
  haveI := spectralNormedField_isUltrametricDist K L
  ValuativeRel.ofValuation (NormedField.valuation (K := L))

@[instance_reducible]
def algebraicTopology : TopologicalSpace L :=
  (spectralNormedField K L).toUniformSpace.toTopologicalSpace

theorem algebraicValuativeRel_vle_iff (x y : L) :
    letI := normedField K
    letI := algebraicValuativeRel K L
    x ≤ᵥ y ↔ spectralNorm K L x ≤ spectralNorm K L y := Iff.rfl

theorem algebraicValuativeRel_valuativeExtension :
    letI := algebraicValuativeRel K L
    ValuativeExtension K L := by
  let := algebraicValuativeRel K L
  constructor
  intro a b
  rw [algebraicValuativeRel_vle_iff]
  let := normedField K
  rw [← normedField_norm_le_norm_iff]
  rw [← spectralNormedField_norm_algebraMap K L a, ← spectralNormedField_norm_algebraMap K L b]
  rfl

theorem algebraicValuativeRel_isNontrivial :
    letI := algebraicValuativeRel K L
    IsNontrivial L := by
  let := spectralNormedField K L
  have := spectralNormedField_isUltrametricDist K L
  let := algebraicValuativeRel K L
  have hc : (NormedField.valuation (K := L)).Compatible := Valuation.Compatible.ofValuation _
  rw [isNontrivial_iff_isNontrivial (NormedField.valuation (K := L))]
  infer_instance

theorem algebraicTopology_isValuativeTopology :
    letI := algebraicValuativeRel K L
    letI := algebraicTopology K L
    IsValuativeTopology L := by
  let := spectralNormedField K L
  have := spectralNormedField_isUltrametricDist K L
  let := algebraicValuativeRel K L
  have hc : (NormedField.valuation (K := L)).Compatible := Valuation.Compatible.ofValuation _
  exact IsValuativeTopology.of_mem_nhds_zero_iff_vle (NormedField.valuation (K := L))
    (fun {s} ↦ (NormedField.toValued (K := L)).is_topological_valuation s)

end Existence

section SeparableClosure

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

instance separableClosure_valuativeRel : ValuativeRel (SeparableClosure K) :=
  algebraicValuativeRel K (SeparableClosure K)

instance separableClosure_topologicalSpace : TopologicalSpace (SeparableClosure K) :=
  algebraicTopology K (SeparableClosure K)

instance separableClosure_valuativeExtension : ValuativeExtension K (SeparableClosure K) :=
  algebraicValuativeRel_valuativeExtension K (SeparableClosure K)

instance separableClosure_isValuativeTopology : IsValuativeTopology (SeparableClosure K) :=
  algebraicTopology_isValuativeTopology K (SeparableClosure K)

instance separableClosure_isNontrivial : IsNontrivial (SeparableClosure K) :=
  algebraicValuativeRel_isNontrivial K (SeparableClosure K)

end SeparableClosure

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.valuativeRel_eq_of_isAlgebraic
#print axioms GroundTheory.LocalField.algebraicTopology_isValuativeTopology
