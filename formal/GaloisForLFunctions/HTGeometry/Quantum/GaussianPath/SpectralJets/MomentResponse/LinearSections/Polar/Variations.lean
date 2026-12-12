import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Loss
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Slicing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear

/-! # The three sets of longitudinal factors

Charge one coordinate per linear form. Dependence between the
different factors has no effect on the dyadic loss bound. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open MeasureTheory ProbabilityTheory Disorder
open private real_sections from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.SharedDraw
open private gaussian_segment from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear
variable {I : Type} [Fintype I] {K : ℕ}

private theorem affine (i j : I) (c : ℝ) (hc : i = j → c = 0) {r : ℝ} (hr : 0 ≤ r) :
    (law I).real {x | |x i - c*x j| < r} ≤ r := by
  classical
  let a (k : I) : ℝ := if k=i then 0 else 1
  let b (k : I) : ℝ := if k=i then 1 else 0
  have hp := mix_law a b (fun k => by by_cases hk : k=i <;> simp [a,b,hk])
  let μ := law I
  let S := {x : I → ℝ | |x i - c*x j| < r}
  have hm : MeasurableSet S :=
    (isOpen_lt (by fun_prop : Continuous (fun x : I → ℝ => |x i - c*x j|))
      (show Continuous (fun _ : I → ℝ => r) from continuous_const)).measurableSet
  let F := mix a b ⁻¹' S
  have hf : MeasurableSet F := hm.preimage hp.measurable
  let q (x : I → ℝ) := μ.real (Prod.mk x ⁻¹' F)
  have hi : Integrable q μ := Integrable.of_bound
    (measurable_measure_prodMk_left hf).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun _ => (Real.norm_of_nonneg measureReal_nonneg).le.trans measureReal_le_one)
  have hq (x) : q x ≤ r := by
    let E := Set.Icc (c*x j-r) (c*x j+r)
    have hs : Prod.mk x ⁻¹' F ⊆ (fun y => y i) ⁻¹' E := by
      intro y hy
      have he : mix a b (x,y) i = y i := by simp [mix,a,b]
      have hj : c * mix a b (x,y) j = c*x j := by
        by_cases h : j=i
        · rw [hc h.symm,zero_mul,zero_mul]
        · simp only [mix,a,b,if_neg h,one_mul,zero_mul,add_zero]
      change |mix a b (x,y) i - c*mix a b (x,y) j| < r at hy
      rw [he,hj] at hy
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    apply (measureReal_mono (μ:=μ) hs).trans
    have hev := measurePreserving_eval (fun _ : I => gaussianReal 0 1) i
    exact (hev.measureReal_preimage measurableSet_Icc.nullMeasurableSet).trans_le
      (gaussian_segment (c*x j) hr)
  change μ.real S ≤ _
  rw [←hp.measureReal_preimage hm.nullMeasurableSet,real_sections μ μ hf]
  apply (integral_mono hi (integrable_const r) hq).trans_eq
  rw [integral_const,probReal_univ,one_smul]

def side (c : ℝ) (z : Fin K → ℝ) (ij : Fin K × Fin K) : ℝ :=
  if ij.1 < ij.2 then z ij.2 - c*z ij.1 else 1

def payment (K : ℕ) : ℝ := (1/2:ℝ)^(24*K^2)

def factors (z : Fin K → ℝ) : Prop :=
  payment K ≤ (∏ i, |z i|) ∧
    payment K ≤ (∏ ij, |side 1 z ij|) ∧ payment K ≤ (∏ ij, |side (-1) z ij|)

private theorem side_tail (hK : 0 < K) (a : Fin K → I) (ha : Function.Injective a) (c : ℝ) :
    (law I).real {x | ∏ ij, |side c (x ∘ a) ij| < payment K} ≤ 1/12 := by
  apply product_tail (law I) (d:=K^2) (by positivity) (by rw [Fintype.card_prod,
    Fintype.card_fin,sq]) (fun ij x => side c (x ∘ a) ij)
  · intro ij
    unfold side
    split <;> fun_prop
  intro ij r hr
  by_cases h : ij.1 < ij.2
  · simp only [side,if_pos h,Function.comp_apply]
    exact affine _ _ _ (fun he => (h.ne (ha he.symm)).elim) hr.1
  · simp only [side,if_neg h,abs_one,not_lt.mpr hr.2,Set.setOf_false,measureReal_empty]
    exact hr.1

theorem factors_tail (hK : 0 < K) (a : Fin K → I) (ha : Function.Injective a) :
    (law I).real {x | ¬factors (x ∘ a)} ≤ 1/4 := by
  let μ := law I
  have h₁ : μ.real {x | ∏ i, |x (a i)| < payment K} ≤ 1/12 := by
    apply product_tail μ (d:=K^2) (by positivity) (by
      rw [Fintype.card_fin,sq]
      exact Nat.le_mul_of_pos_left _ hK)
      (fun i x => x (a i)) (fun _ => measurable_pi_apply _)
    intro i r hr
    simpa only [zero_mul,sub_zero] using affine (a i) (a i) 0 (fun _ => rfl) hr.1
  let S (c : ℝ) := {x : I → ℝ | ∏ ij, |side c (x ∘ a) ij| < payment K}
  have hs : {x | ¬factors (x ∘ a)} ⊆ {x | ∏ i, |x (a i)| < payment K} ∪
      (S 1 ∪ S (-1)) := by
    intro x hx
    by_contra! h
    simp only [Set.mem_union,Set.mem_setOf_eq,S,not_or,not_lt] at h
    exact hx h
  have h₂ : μ.real (S 1 ∪ S (-1)) ≤ 1/12+1/12 :=
    (measureReal_union_le ..).trans (add_le_add (side_tail hK a ha 1) (side_tail hK a ha (-1)))
  exact (measureReal_mono hs).trans ((measureReal_union_le ..).trans
    ((add_le_add h₁ h₂).trans (by norm_num)))

#print axioms factors_tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
