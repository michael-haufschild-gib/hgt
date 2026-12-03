import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.IndexRange

/-! # A finite positive approximation to the mass of a dilated event -/

open MeasureTheory Set Real
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
open private weight_bounds from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.GaussianWeights
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Gaussian energy moments on an event, using only the relevant range of orders. -/
def band (A : Set (ι → ℝ)) (T : ℝ) : ℝ :=
  let m := Fintype.card ι
  T⁻¹^m * ∫ x in A, ∑ j ∈ Finset.Ico (lowerOrder m T) (upperOrder m T),
    argument T⁻¹ x^j/(j.factorial:ℝ) ∂law ι

theorem band_bounds (A : Set (ι → ℝ)) (hA : MeasurableSet A) {T : ℝ} (hT : 2≤T) :
    let m := Fintype.card ι
    0≤band A T ∧ (law ι).real ((fun x : ι → ℝ => T • x) ⁻¹' A)-band A T ∈
      Icc 0 ((3/4:ℝ)^m+(20/21:ℝ)^m) := by
  intro m
  let L := lowerOrder m T
  let R := upperOrder m T
  have hq : T⁻¹∈Ioc (0:ℝ) 1 := ⟨inv_pos.mpr (by linarith only [hT]),inv_le_one_of_one_le₀ (by linarith only [hT])⟩
  have g : 0≤T^2-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith only [hT]))
  have hlr : L≤R := by
    apply Nat.mul_le_mul_right
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (div_nonneg g (by norm_num))).trans ((by linarith only [g] :
      (T^2-1)/4≤2*(T^2-1)).trans (Nat.le_ceil _))
  obtain ⟨high,low⟩ := discarded_orders A hA hT
  have he : band A T=score A T⁻¹ R-score A T⁻¹ L := by
    have hj (x : ι → ℝ) : ∑ j ∈ Finset.Ico L R, argument T⁻¹ x^j/(j.factorial:ℝ) =
        weight R (argument T⁻¹ x)-weight L (argument T⁻¹ x) := Finset.sum_Ico_eq_sub _ hlr
    change T⁻¹^m*(∫ x in A, ∑ j ∈ Finset.Ico L R, argument T⁻¹ x^j/(j.factorial:ℝ) ∂law ι)=_
    simp only [hj]
    rw [integral_sub ((weight_bounds (ι:=ι) hq R).2.2.integrableOn (s:=A))
      ((weight_bounds (ι:=ι) hq L).2.2.integrableOn (s:=A)),mul_sub]
    rfl
  refine ⟨?_,?_⟩
  · apply mul_nonneg (pow_nonneg hq.1.le _)
    apply integral_nonneg
    exact fun x => Finset.sum_nonneg fun _ _ => div_nonneg
      (pow_nonneg ((weight_bounds hq R).1 x) _) (Nat.cast_nonneg _)
  · rw [he]
    exact ⟨by linarith only [high.1,low.1],by linarith only [high.2,low.2]⟩

end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
