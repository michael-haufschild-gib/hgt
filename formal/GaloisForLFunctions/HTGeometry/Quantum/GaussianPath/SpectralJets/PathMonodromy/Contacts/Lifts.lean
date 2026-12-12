import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Null sets at countably specified windings, with arbitrary real lifts -/

open MeasureTheory Set Real
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {r : ℕ}

/-- Restore a gap and the residual frequencies from the contact date
and lifted phase differences. The winding and lift integers are fixed. -/
private def recover (q : ℝ) (m : Fin r → ℤ) (p : ℝ × (Fin r → ℝ)) :=
  (2*π*q/p.1,q⁻¹ • (p.2 + fun i => (m i : ℝ)))

private theorem recover_null (q : ℝ) (m : Fin r → ℤ)
    {N : Set (ℝ × (Fin r → ℝ))} (hN : volume N = 0) :
    volume (recover q m '' (N ∩ {p | p.1 ≠ 0})) = 0 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin r → ℝ))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null inter_subset_left hN)
  intro p hp
  have hd : DifferentiableAt ℝ (fun t : ℝ => 2*π*q/t) p.1 :=
    (differentiableAt_const _).fun_div differentiableAt_id hp.2
  exact ((hd.comp p differentiableAt_fst).prodMk
    ((differentiableAt_snd.add_const (fun i => (m i : ℝ))).const_smul q⁻¹)).differentiableWithinAt

private theorem lift_integer {v z : Fin r → ℝ}
    (h : ∀ i, (↑(v i) : UnitAddCircle) = ↑(z i)) :
    ∃ m : Fin r → ℤ, z + (fun i => (m i : ℝ)) = v := by
  have hi (i) : ∃ a : ℤ, (a : ℝ) = v i - z i := by
    have he : (↑(v i - z i) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
    simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff 1).mp he
  choose m hm using hi
  exact ⟨m,funext fun i => by rw [Pi.add_apply,hm,add_comm,sub_add_cancel]⟩

/-- One null exception in gap and frequency space works for all contacts
in the specified countable family, with no measurability requirement
on the choices of the index, the date or the lifts. -/
theorem avoid_contact_lifts (Q : ℤ → ℝ) {N : Set (ℝ × (Fin r → ℝ))} (hN : volume N = 0) :
    ∀ᵐ p : ℝ × (Fin r → ℝ), ∀ n : ℤ, Q n ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      t*p.1 = 2*π*Q n → ∀ z : Fin r → ℝ,
      (∀ i, (↑(Q n * p.2 i) : UnitAddCircle) = ↑(z i)) → (t,z) ∉ N := by
  apply ae_all_iff.mpr
  intro n
  have h (m : Fin r → ℤ) := measure_eq_zero_iff_ae_notMem.mp (recover_null (Q n) m hN)
  filter_upwards [ae_all_iff.mpr h] with p hp hq t ht he z hz hn
  obtain ⟨m,hm⟩ := lift_integer (v := Q n • p.2) hz
  apply hp m
  refine ⟨(t,z),⟨hn,ht⟩,?_⟩
  simp only [recover,hm,inv_smul_smul₀ hq,←he,mul_div_cancel_left₀ _ ht]

#print axioms avoid_contact_lifts
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
