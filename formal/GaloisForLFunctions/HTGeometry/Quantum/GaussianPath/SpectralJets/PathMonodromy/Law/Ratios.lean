import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Joint density of a pivot and the readings in pivot units -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {r : ℕ}

/-- Frequencies read at consecutive laps of the zeroth frequency. -/
def ratios (y : Fin (r+1) → ℝ) (j : Fin r) : ℝ := y j.succ / y 0

private def normalize (p : ℝ × (Fin r → ℝ)) := (p.1,p.1⁻¹ • p.2)

private theorem normalize_measurable :
    Measurable (normalize (r := r)) :=
  measurable_fst.prodMk (measurable_fst.inv.smul measurable_snd)

/-- Dividing by the pivot preserves null preimages on every nonzero slice. -/
private theorem normalize_ac : (volume.map (normalize (r := r))) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  rw [Measure.map_apply normalize_measurable hS,Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hz
  have hn : ∀ᵐ p ∂(volume.prod volume), p ∉ S := measure_eq_zero_iff_ae_notMem.mp hz
  have hs := (Measure.ae_prod_iff_ae_ae hS.compl).mp hn
  have h0 : ∀ᵐ a : ℝ, a ≠ 0 := by simp [ae_iff]
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (Measure.ae_prod_iff_ae_ae (normalize_measurable hS).compl).mpr
  filter_upwards [hs,h0] with a ha ha'
  have he : volume (Prod.mk a ⁻¹' S) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ha
  have hd := Measure.addHaar_preimage_smul volume (inv_ne_zero ha') (Prod.mk a ⁻¹' S)
  rw [he,mul_zero] at hd
  exact measure_eq_zero_iff_ae_notMem.mp hd

theorem joint_ratios_ac {μ : Measure (Fin (r+1) → ℝ)} (hμ : μ ≪ volume) :
    μ.map (fun y => (y 0, ratios y)) ≪ volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have hs : μ.map e ≪ volume := (hμ.map he.measurable).trans he.quasiMeasurePreserving.absolutelyContinuous
  have hn := (hs.map normalize_measurable).trans normalize_ac
  rw [Measure.map_map normalize_measurable he.measurable] at hn
  have h : normalize ∘ e = fun y => (y 0, ratios y) := by
    funext y
    refine Prod.ext rfl ?_
    funext i
    change (y 0)⁻¹ * y ((0 : Fin (r+1)).succAbove i) = y i.succ / y 0
    rw [Fin.zero_succAbove,div_eq_inv_mul]
  rwa [h] at hn

theorem ratios_ac {μ : Measure (Fin (r+1) → ℝ)} (hμ : μ ≪ volume) :
    μ.map ratios ≪ volume := by
  have hf : Measurable (fun y : Fin (r+1) → ℝ => (y 0, ratios y)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_lambda _
      fun i => (measurable_pi_apply i.succ).div (measurable_pi_apply 0))
  have hm := (joint_ratios_ac hμ).map measurable_snd
  rw [Measure.map_map measurable_snd hf] at hm
  refine hm.trans (Measure.AbsolutelyContinuous.mk fun N hN hn => ?_)
  rw [Measure.map_apply measurable_snd hN,Measure.volume_eq_prod]
  have he : (Prod.snd : ℝ × (Fin r → ℝ) → _) ⁻¹' N = univ ×ˢ N := by ext; simp
  rw [he,Measure.prod_prod,hn,mul_zero]

#print axioms joint_ratios_ac
#print axioms ratios_ac
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
