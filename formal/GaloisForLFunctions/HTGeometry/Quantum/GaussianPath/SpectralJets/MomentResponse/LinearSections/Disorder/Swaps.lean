import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exponential moments from independent coordinate swaps

For two independent copies of a product law, symmetrise an
antisymmetric function by one coordinate at a time. Each swap
of oscillation at most two costs at most exp(t²). -/

open MeasureTheory Finset
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Pairs (I : Type) := I → ℝ × ℝ

def flipAt (i : I) (z : Pairs I) : Pairs I := fun j =>
  if j=i then (z j).swap else z j

def reverseAll (z : Pairs I) : Pairs I := fun j => (z j).swap

private theorem flip_preserves (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (flipAt i)
      (Measure.pi fun _ => ν.prod ν) (Measure.pi fun _ => ν.prod ν) := by
  let f (j : I) (p : ℝ × ℝ) := if j=i then p.swap else p
  refine measurePreserving_pi (fun _ => ν.prod ν) (fun _ => ν.prod ν) (f:=f) fun j => ?_
  by_cases h : j = i
  · simpa only [f,if_pos h] using (Measure.measurePreserving_swap (μ:=ν) (ν:=ν))
  · simp only [f,if_neg h]
    exact MeasurePreserving.id _

omit [Fintype I] in
private theorem flip_comm (i j : I) (z : Pairs I) :
    flipAt i (flipAt j z) = flipAt j (flipAt i z) := by
  funext k
  unfold flipAt
  split <;> split <;> rfl

omit [Fintype I] in
private theorem flip_rev (i : I) (z : Pairs I) :
    flipAt i (reverseAll z) = reverseAll (flipAt i z) := by
  funext k
  by_cases h : k=i <;> simp only [flipAt,reverseAll,h,if_true,if_false]

private theorem all_fixed {h : Pairs I → ℝ} (hf : ∀ i z, h (flipAt i z) = h z)
    (z : Pairs I) : h (reverseAll z) = h z := by
  have he (s : Finset I) : h (fun j => if j ∈ s then (z j).swap else z j) = h z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      apply Eq.trans _ ih
      rw [←hf i (fun j => if j ∈ s then (z j).swap else z j)]
      apply congrArg h
      funext j
      by_cases hj : j=i
      · subst j
        simp only [mem_insert_self,if_true,flipAt,hi,if_false]
      · simp only [flipAt,mem_insert,hj,false_or,if_false]
  unfold reverseAll
  simpa only [Finset.mem_univ,if_true] using he Finset.univ

private theorem two_exps (x y t : ℝ) (h : |x-y| ≤ 2) :
    Real.exp (t*x) + Real.exp (t*y) ≤ 2*Real.exp (t^2)*Real.exp (t*((x+y)/2)) := by
  let u := t*((x-y)/2)
  have hu : u^2/2 ≤ t^2 := by
    have hj : ((x-y)/2)^2 ≤ 2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    rw [show u^2=t^2*((x-y)/2)^2 by rw [show u=t*((x-y)/2) by rfl,mul_pow]]
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg t)]
  have he := (Real.cosh_le_exp_half_sq u).trans (Real.exp_le_exp.mpr hu)
  rw [Real.cosh_eq] at he
  have hm : Real.exp u + Real.exp (-u) ≤ 2 * Real.exp (t^2) := by linarith only [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (Real.exp_pos (t*((x+y)/2))).le)
  rw [add_mul,←Real.exp_add,←Real.exp_add,
    show u+t*((x+y)/2) = t*x by dsimp only [u]; ring,
    show -u+t*((x+y)/2) = t*y by dsimp only [u]; ring]

private theorem price (x y t : ℝ) (h : |x-y| ≤ 2) :
    ENNReal.ofReal (Real.exp (t*x)) + ENNReal.ofReal (Real.exp (t*y)) ≤
      (2 * ENNReal.ofReal (Real.exp (t^2))) * ENNReal.ofReal (Real.exp (t*((x+y)/2))) := by
  have hb := ENNReal.ofReal_le_ofReal (two_exps x y t h)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num)] at hb
  norm_num at hb
  exact hb

theorem swap_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (s : Finset I) (h : Pairs I → ℝ) (hm : Measurable h)
    (hr : ∀ z, h (reverseAll z) = -h z) (hd : ∀ i z, |h z-h (flipAt i z)| ≤ 2)
    (hf : ∀ i ∉ s, ∀ z, h (flipAt i z) = h z) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t*h z)) ∂Measure.pi (fun _ => ν.prod ν)) ≤
      ENNReal.ofReal (Real.exp (s.card*t^2)) := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have he (z) : h z = 0 := by
      have ha := all_fixed (fun i => hf i (notMem_empty i)) z
      linarith only [ha,hr z]
    simp only [he,mul_zero,Real.exp_zero,lintegral_const,measure_univ,mul_one,
      card_empty,Nat.cast_zero,zero_mul,le_refl]
  | @insert i s hi ih =>
    let μ : Measure (Pairs I) := Measure.pi (fun _ => ν.prod ν)
    let g (z : Pairs I) := (h z + h (flipAt i z))/2
    have hp := flip_preserves ν i
    have hg : Measurable g := (hm.add (hm.comp hp.measurable)).div_const _
    have hrev (z) : g (reverseAll z) = -g z := by
      dsimp only [g]
      rw [flip_rev,hr,hr]
      ring
    have hdiff (j z) : |g z-g (flipAt j z)| ≤ 2 := by
      dsimp only [g]
      rw [flip_comm i j]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hd j z)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hd j (flipAt i z))
      exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
    have hfree (j) (hj : j ∉ s) (z) : g (flipAt j z) = g z := by
      dsimp only [g]
      by_cases he : j=i
      · subst j
        have hinv : flipAt i (flipAt i z) = z := by
          funext k
          unfold flipAt
          split <;> rfl
        rw [hinv,add_comm]
      · have hj' : j ∉ insert i s := by simp only [mem_insert,he,hj,or_self,not_false_eq_true]
        rw [flip_comm i j,hf j hj',hf j hj']
    have hrec := ih g hg hrev hdiff hfree
    let f (z : Pairs I) := ENNReal.ofReal (Real.exp (t*h z))
    let k (z : Pairs I) := ENNReal.ofReal (Real.exp (t*g z))
    have hm₁ : Measurable f := (measurable_const.mul hm).exp.ennreal_ofReal
    have hm₂ : Measurable k := (measurable_const.mul hg).exp.ennreal_ofReal
    have he : (∫⁻ z, f z + f (flipAt i z) ∂μ) ≤
        ∫⁻ z, (2 * ENNReal.ofReal (Real.exp (t^2))) * k z ∂μ :=
      lintegral_mono fun z => price _ _ _ (hd i z)
    have he' : (∫⁻ z, f (flipAt i z) ∂μ) = ∫⁻ z, f z ∂μ := hp.lintegral_comp hm₁
    rw [lintegral_add_left hm₁,he',←two_mul,lintegral_const_mul _ hm₂,mul_assoc] at he
    have hh := (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp he
    apply (hh.trans (mul_le_mul_right hrec _)).trans_eq
    rw [←ENNReal.ofReal_mul (by positivity), ←Real.exp_add,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

#print axioms swap_moment

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
