import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.CoordinateCover
import Mathlib.Order.Interval.Finset.Fin

/-! # Product-measure expansion by r-coordinate repairs -/

open Set MeasureTheory Finset
open scoped ENNReal

namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
noncomputable section

/-- Completing every r-coordinate plane through A forces B to have mass
at least mass(A) to the power (d−r)/d. -/
theorem repair_plane_mass {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d r : ℕ} (hr : r < d)
    {A B : Set (Fin d → X)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hrepair : ∀ S : Finset (Fin d), S.card ≤ r → ∀ x ∈ A,
      ∀ y : Fin d → X, (∀ j ∉ S, y j = x j) → y ∈ B) :
    let ν := Measure.pi (fun _ : Fin d => μ)
    ν.real A ≤ ν.real B ^ ((d:ℝ)/((d-r:ℕ):ℝ)) := by
  classical
  intro ν
  letI : NeZero d := ⟨by omega⟩
  let z : Fin d := ⟨r,hr⟩
  let S (i : Fin d) := (Finset.Iio z).map (Equiv.addRight i).symm.toEmbedding
  let active (j : Fin d) := Finset.univ \ S j
  have hS (i : Fin d) : (S i).card = r := by
    rw [show S i = _ from rfl, Finset.card_map,Fin.card_Iio]
  have hmem (i j : Fin d) : j∈S i ↔ i∈S j := by
    simp only [S, Finset.mem_map_equiv,Equiv.symm_symm,Finset.mem_Iio]
    change j+i < z ↔ i+j < z
    rw [add_comm j i]
  have ha (j : Fin d) : (active j).card = d-r := by
    rw [show active j = _ from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS]
  let μ' := fun _ : Fin d => μ
  let f : (Fin d → X) → ℝ≥0∞ := B.indicator 1
  let g (i : Fin d) := lmarginal μ' (S i) f
  have hf : Measurable f := measurable_one.indicator hB
  have hg (i : Fin d) : Measurable (g i) := hf.lmarginal μ'
  let p : ℝ := 1/((d-r:ℕ):ℝ)
  have hpos : 0 < ((d-r:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have hp : 0 ≤ p := one_div_nonneg.mpr hpos.le
  have htotal (j : Fin d) : ∑ _i ∈ active j, p = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul,ha,p,mul_one_div_cancel hpos.ne']
  have hind (j i : Fin d) (hi : i ∉ active j) (x : Fin d → X) (y : X) :
      g i (Function.update x j y) = g i x := by
    apply lmarginal_update_of_mem
    exact (hmem i j).mpr (by simpa [active] using hi)
  have hprod := coordinate_cover_integral μ' active g hg hind hp htotal
  have hmass (i : Fin d) : ∫⁻ x, g i x ∂ν = ν B := by
    rw [←lintegral_indicator_one hB]
    apply lintegral_eq_of_lmarginal_eq (S i) (hg i) hf
    funext x
    have hc (y : S i → X) : g i (Function.updateFinset x (S i) y) = g i x :=
      lmarginal_congr μ' f (fun j hj => by simp only [Function.updateFinset,hj,dif_neg,not_false_eq_true])
    change (∫⁻ y, g i (Function.updateFinset x (S i) y) ∂Measure.pi (fun _ : S i => μ)) = g i x
    simp only [hc,lintegral_const,measure_univ,mul_one]
  have hlines (i : Fin d) (x : Fin d → X) (hx : x ∈ A) : g i x = 1 := by
    have hinner (y : S i → X) : f (Function.updateFinset x (S i) y) = 1 :=
      indicator_of_mem (hrepair (S i) (hS i).le x hx _ (fun j hj => by
        simp only [Function.updateFinset,hj,dif_neg,not_false_eq_true])) _
    change (∫⁻ y : S i → X, f (Function.updateFinset x (S i) y) ∂Measure.pi (fun _ : S i => μ)) = 1
    simp only [hinner,lintegral_const,measure_univ,mul_one]
  have hle : ν A ≤ (ν B)^((d:ℝ)/((d-r:ℕ):ℝ)) := by
    rw [←lintegral_indicator_one hA]
    refine (lintegral_mono (fun x => ?_)).trans (hprod.trans_eq ?_)
    · by_cases hx : x∈A
      · simp only [indicator_of_mem hx,Pi.one_apply,hlines _ x hx,ENNReal.one_rpow,prod_const_one,le_refl]
      · simp only [indicator_of_notMem hx,zero_le]
    · change (∏ i, (∫⁻ x, g i x ∂ν)^p) = _
      simp only [hmass,prod_const,Finset.card_univ,Fintype.card_fin]
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
      congr 1
      dsimp only [p]
      ring
  have hfin := ENNReal.rpow_ne_top_of_nonneg (div_nonneg (Nat.cast_nonneg d) hpos.le) (measure_ne_top ν B)
  simpa only [measureReal_def,ENNReal.toReal_rpow] using ENNReal.toReal_mono hfin hle

#print axioms repair_plane_mass
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
