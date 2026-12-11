import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowProfile

/-! # Pasting translated hard windows along one frozen evolution -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation AccuracyScales.TenthPlateau
noncomputable section

private theorem shifted_record (A : Set ℝ) (hA : MeasurableSet A) (a T z : ℝ) :
    volume.real (((fun t : ℝ => t+z) ⁻¹' A) ∩ Icc a (a+T)) =
      volume.real (A ∩ Icc (a+z) (a+z+T)) := by
  have he : ((fun t : ℝ => t+z) ⁻¹' A) ∩ Icc a (a+T) =
      (fun t : ℝ => t+z) ⁻¹' (A ∩ Icc (a+z) (a+z+T)) := by
    ext t
    change (_ ∧ (a≤t ∧ t≤a+T)) ↔ (_ ∧ (a+z≤t+z ∧ t+z≤a+z+T))
    rw [add_right_comm a z T,add_le_add_iff_right,add_le_add_iff_right]
    rfl
  rw [he]
  exact (measurePreserving_add_right volume z).measureReal_preimage
    (hA.inter measurableSet_Icc).nullMeasurableSet

/-- Neighboring windows paste at their common endpoint. Lower translated
fractions pay at most the sum of the two exceptional fractions. -/
theorem hardWindowFractionLower_add {K s : ℕ} (H : selfAdjoint (Register K))
    {R S p q : ℝ}
    (hp : hardWindowFractionLower H s R p) (hq : hardWindowFractionLower H s S q) :
    hardWindowFractionLower H s (R+S) (p+q-1) := by
  let A := tenthPlateauCore H s 0 R
  let B := tenthPlateauCore H s 0 S
  let C := tenthPlateauCore H s 0 (R+S)
  have hA : MeasurableSet A := measurableSet_tenthPlateauCore ..
  have hB : MeasurableSet B := measurableSet_tenthPlateauCore ..
  have hsub : (fun t : ℝ => t+(-S)) ⁻¹' A ∩ (fun t : ℝ => t+R) ⁻¹' B ⊆ C := by
    intro t ht u hu i hi
    obtain ⟨hlo,hhi⟩ := abs_le.mp hu
    by_cases hside : u ≤ R-S
    · apply ht.1 (u+S) (abs_le.mpr ⟨by linarith only [hlo],by linarith only [hside]⟩) i
      simpa only [show t+ -S+(u+S)=t+u by ring] using hi
    · apply ht.2 (u-R) (abs_le.mpr ⟨by linarith only [le_of_not_ge hside],by linarith only [hhi]⟩) i
      simpa only [show t+R+(u-R)=t+u by ring] using hi
  intro o γ hγ
  let δ := (p+q-1-γ)/3
  have hδ : 0<δ := by dsimp [δ]; linarith only [hγ]
  have hl := hp (fun T => o T+(-S)) (p-δ) (sub_lt_self p hδ)
  have hr := hq (fun T => o T+R) (q-δ) (sub_lt_self q hδ)
  filter_upwards [hl,hr,eventually_gt_atTop (0:ℝ)] with T ha hb hT
  let I := Icc (o T) (o T+T)
  let X := (fun t : ℝ => t+(-S)) ⁻¹' A ∩ I
  let Y := (fun t : ℝ => t+R) ⁻¹' B ∩ I
  have hfin : volume I ≠ ⊤ := measure_Icc_lt_top.ne
  have hsum := measureReal_union_add_inter₀ (μ:=volume)
    ((hB.preimage (measurable_id.add_const R)).inter measurableSet_Icc).nullMeasurableSet
    (show volume X ≠ ⊤ from measure_ne_top_of_subset inter_subset_right hfin)
    (show volume Y ≠ ⊤ from measure_ne_top_of_subset inter_subset_right hfin)
  change volume.real (X∪Y)+volume.real (X∩Y) = volume.real X+volume.real Y at hsum
  have hU : volume.real (X∪Y) ≤ T := by
    apply (measureReal_mono (union_subset inter_subset_right inter_subset_right) hfin).trans_eq
    rw [show I=Icc _ _ from rfl,Real.volume_real_Icc_of_le (le_add_of_nonneg_right hT.le),add_sub_cancel_left]
  have hI : volume.real (X∩Y) ≤ volume.real (C∩I) := by
    apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right hfin)
    exact fun _ h => ⟨hsub ⟨h.1.1,h.2.1⟩,h.1.2⟩
  rw [←shifted_record A hA (o T) T (-S)] at ha
  rw [←shifted_record B hB (o T) T R] at hb
  have hnorm : volume.real X/T+volume.real Y/T ≤ 1+volume.real (C∩I)/T := by
    rw [←add_div,←div_self hT.ne',←add_div]
    apply div_le_div_of_nonneg_right _ hT.le
    linarith only [hsum,hI,hU]
  change γ < volume.real (C∩I)/T
  change p-δ < volume.real X/T at ha
  change q-δ < volume.real Y/T at hb
  dsimp only [δ] at ha hb
  linarith only [hnorm,ha,hb,hγ]

/-- Multiplying a window radius by n costs at most n times the exceptional
fraction, with no independence between the n neighboring intervals. -/
theorem hardWindowFractionLower_mul_nat {K s : ℕ} (H : selfAdjoint (Register K))
    {R p : ℝ} (h : hardWindowFractionLower H s R (1-p))
    (n : ℕ) (hn : 1≤n) : hardWindowFractionLower H s ((n:ℝ)*R) (1-(n:ℝ)*p) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_one,one_mul] using h
  | succ n _ ih =>
    have hh := hardWindowFractionLower_add H ih h
    convert hh using 1 <;> push_cast <;> ring

/-- A Gaussian exceptional fraction can be spent equally on the window
length and on the fraction of exceptional enlarged centers. -/
theorem hardWindowFractionLower_exp {K s : ℕ} (H : selfAdjoint (Register K))
    {R u : ℝ} (h : hardWindowFractionLower H s R (1-Real.exp (-(2*u^2)))) :
    hardWindowFractionLower H s ((⌊Real.exp (u^2)⌋₊:ℝ)*R) (1-Real.exp (-u^2)) := by
  let n : ℕ := ⌊Real.exp (u^2)⌋₊
  have hn : 1≤n := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp (sq_nonneg u))
  have hbad : (n:ℝ)*Real.exp (-(2*u^2)) ≤ Real.exp (-u^2) := by
    apply (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    congr 1
    ring
  intro o γ hγ
  exact hardWindowFractionLower_mul_nat H h n hn o γ (hγ.trans_le (sub_le_sub_left hbad 1))

#print axioms hardWindowFractionLower_mul_nat
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
