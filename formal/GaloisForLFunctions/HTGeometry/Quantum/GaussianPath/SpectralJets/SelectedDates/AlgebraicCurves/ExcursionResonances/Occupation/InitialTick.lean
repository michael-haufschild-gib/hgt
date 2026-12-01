import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.VisitIndices.Counting

/-! # Transporting a lower frequency from the first tick to the original clock -/

open Set MeasureTheory Filter Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section

/-- A collection of certified hits beginning at any finite tick bounds
the limiting physical frequency on the original clock. -/
theorem frequency_floor_after {X : Type*} [MeasurableSpace X] (f : ℕ → X) (m : ℕ)
    (A : Set X) (hA : MeasurableSet A) (hit : ℕ → Prop) (p b : ℝ)
    (hp : Tendsto (fun n => (integerClockPrefixLaw f n : Measure _).real A) atTop (𝓝 p))
    (hb : Tendsto (fun n : ℕ => (Nat.count hit n:ℝ)/n) atTop (𝓝 b))
    (hs : ∀ n, hit n → f (n+m)∈A) : b≤p := by
  classical
  let h (n : ℕ) := f n∈A
  have hc (n : ℕ) : Nat.count hit n≤Nat.count h (n+m) := by
    rw [Nat.count_add']
    exact (Nat.count_mono_left (p:=hit) (q:=fun k => h (k+m)) (fun k _ => hs k)).trans (Nat.le_add_right _ _)
  have hfreq : Tendsto (fun n : ℕ => (Nat.count h n:ℝ)/n) atTop (𝓝 p) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply hp.congr
    intro n
    rw [prefix_count _ _ hA]
    simp only [h,Nat.cast_add,Nat.cast_one]
  have hh : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+m)) atTop (𝓝 1) := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ)).comp (tendsto_add_atTop_nat m)
    have hlim := (tendsto_const_nhds (x:=(1:ℝ))).sub H
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply,Nat.cast_add]
    have hp' : 0<(n:ℝ)+m := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) (Nat.cast_nonneg _)
    field_simp [hp'.ne']
    abel
  have hl := hb.mul hh
  rw [mul_one] at hl
  apply le_of_tendsto_of_tendsto hl (hfreq.comp (tendsto_add_atTop_nat m))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Function.comp_apply,Nat.cast_add]
  calc ((Nat.count hit n:ℝ)/(n:ℝ))*((n:ℝ)/((n:ℝ)+m)) =
        (Nat.count hit n:ℝ)/((n:ℝ)+m) := by field_simp
       _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc n)) (by positivity)

#print axioms frequency_floor_after
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
