import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Words
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Majorant

/-! # Time spent near one prescribed diagonal, uniformly in the origin -/

open Finset MeasureTheory
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open PrunedSpectrum
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def coeff (z : I → ℂ) (p : Word I × Word I) :=
  ((1/(12:ℝ)^Fintype.card I:ℝ):ℂ) * (offset z p.1 * conj (offset z p.2))

private def rate (E : I → ℝ) (p : Word I × Word I) := energy E p.2-energy E p.1

private theorem series (E : I → ℝ) (z : I → ℂ) (t : ℝ) :
    ∑ p : Word I × Word I, tone (coeff z p) (rate E p) t =
      1/(12:ℝ)^Fintype.card I * ‖signal E z t‖^2 := by
  rw [Fintype.sum_prod_type,← Complex.ofReal_re (1/(12:ℝ)^Fintype.card I * ‖signal E z t‖^2),
    Complex.ofReal_mul,expansion]
  simp only [tone,coeff,rate,mul_sum,Complex.re_sum,mul_assoc]

/-- Every tested label has its own complex center. -/
def hits (E : I → ℝ) (w : I → ℂ) :=
  {t : ℝ | ∀ i, ‖turn (E i) t-w i‖ ≤ 2/5}

omit [DecidableEq I] in
theorem hits_measurable (E : I → ℝ) (w : I → ℂ) : MeasurableSet (hits E w) := by
  rw [hits,Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => (isClosed_le (by unfold turn; fun_prop)
    continuous_const).measurableSet)

private theorem simplify_price (d : ℕ) :
    ((4:ℝ)^d+2)*(1/(12:ℝ)^d) ≤ 3/(3:ℝ)^d := by
  rw [show (12:ℝ)=4*3 by norm_num,mul_pow,←mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n:=d)])
    (by positivity)

theorem hits_duration (E : I → ℝ) (w : I → ℂ) {δ T : ℝ}
    (hδ : 0 < δ) (hgap : ∀ a b : Word I, a ≠ b → δ ≤ |energy E b-energy E a|)
    (ht : 0 < T) (hp : 2*((4:ℝ)^Fintype.card I)^2 ≤ T*δ) (u : ℝ) :
    volume.real (hits E w ∩ Set.Icc u (u+T)) ≤ 3/(3:ℝ)^Fintype.card I*T := by
  let d := Fintype.card I
  let z := fun i => (ray (w i))⁻¹
  let A : Finset (Word I × Word I) := univ
  let μ := 1/(12:ℝ)^d
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hz (i) : ‖z i‖ = 1 := by simp only [z,norm_inv,ray_norm,inv_one]
  have hc (p) (_ : p ∈ A) : ‖coeff z p‖ ≤ μ := by
    unfold coeff
    rw [norm_mul,norm_mul,Complex.norm_conj,offset_norm hz,offset_norm hz,
      mul_one,mul_one,Complex.norm_real,Real.norm_of_nonneg hμ]
  have hdom (t : ℝ) : (hits E w).indicator (fun _ => (1:ℝ)) t ≤
      μ + ∑ p ∈ A, tone (coeff z p) (rate E p) t := by
    unfold A
    rw [series]
    by_cases h : t ∈ hits E w
    · rw [Set.indicator_of_mem h]
      apply le_add_of_nonneg_of_le hμ
      exact le_trans (by rw [one_div,inv_mul_cancel₀ (by positivity)] :
        1 ≤ 1/(12:ℝ)^d * 12^d) (mul_le_mul_of_nonneg_left (forced h) hμ)
    rw [Set.indicator_of_notMem h]
    exact add_nonneg hμ (by positivity)
  have hW : Fintype.card (Word I) = 4^d := by
    change Fintype.card (I → Fin 4) = 4^Fintype.card I
    rw [Fintype.card_fun,Fintype.card_fin]
  have hpay : 2*(A.card:ℝ) ≤ T*δ := by
    rw [show A.card = _ from card_univ,Fintype.card_prod,hW,←pow_two,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat]
    exact hp
  have hslow : (A.filter fun p => |rate E p| < δ).card ≤ 4^d := by
    let B := (univ : Finset (Word I)).image fun a => (a,a)
    have hs : (A.filter fun p => |rate E p| < δ) ⊆ B := by
      rintro ⟨a,b⟩ h
      have he : a=b := by
        by_contra hn
        exact (hgap a b hn).not_gt (mem_filter.mp h).2
      exact mem_image.mpr ⟨a,mem_univ _,by rw [he]⟩
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_univ.trans hW))
  apply (duration A _ _ (hits_measurable E w) hμ hc hdom hδ ht hpay u).trans
  apply mul_le_mul_of_nonneg_right _ ht.le
  apply le_trans _ (simplify_price d)
  exact mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hslow) _) hμ

#print axioms hits_duration
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
