import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Controlling deep polynomial sublevels by growth on a larger disk

Replace each root factor near 1 by a large constant. This lowers
the modulus on the outer circle. At the centre, each replaced
factor pays for polynomially fine resolution near the root. -/

open Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
noncomputable section
variable {L t : ℝ} {m : ℕ}

private def factor (L : ℝ) (a : ℂ) : ℂ[X] :=
  if ‖1-a‖ ≤ 4 then C (L:ℂ) else X - C a

private def trimmed (L : ℝ) (s : Multiset ℂ) := (s.map (factor L)).prod

private theorem outer (hL : 1 ≤ L) {z : ℂ} (hz : ‖z-1‖ = 2*L+4) (a : ℂ) :
    ‖(factor L a).eval z‖ ≤ ‖z-a‖ := by
  unfold factor
  split
  next h =>
    rw [eval_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL)]
    have hh := norm_sub_le_norm_sub_add_norm_sub z a 1
    rw [hz,norm_sub_rev a] at hh
    linarith only [hh,h,hL]
  next => rw [eval_sub,eval_X,eval_C]

private theorem outer_prod (hL : 1 ≤ L) {z : ℂ} (hz : ‖z-1‖ = 2*L+4) (s : Multiset ℂ) :
    ‖(trimmed L s).eval z‖ ≤ ‖(s.map (z-·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [trimmed]
  | cons a s ih =>
    rw [show trimmed L (a::ₘs) = factor L a * trimmed L s by simp [trimmed],eval_mul,
      Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul]
    exact mul_le_mul (outer hL hz a) ih (norm_nonneg _) (norm_nonneg _)

private theorem inner (hL : 1 ≤ L) (ht : t ∈ Set.Icc (-1:ℝ) 1) (a : ℂ)
    (h : 1 ≤ ‖(t:ℂ)-a‖ * L^m) :
    ‖1-a‖^(m+1) ≤ 4^(m+1) * ‖(t:ℂ)-a‖ * ‖(factor L a).eval 1‖^m := by
  unfold factor
  split
  next ha =>
    rw [eval_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL),mul_assoc]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans (le_mul_of_one_le_right (by positivity) h)
  next ha =>
    have h₁ : ‖1-(t:ℂ)‖ ≤ 2 := by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith only [ht.1]
    have hb : ‖1-a‖ ≤ 4*‖(t:ℂ)-a‖ := by
      linarith only [ha,h₁,norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (t:ℂ) a]
    rw [eval_sub,eval_X,eval_C,pow_succ']
    exact mul_le_mul_of_nonneg_right (hb.trans
      (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 4^(m+1) by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (by omega : 1 ≤ m+1)) (norm_nonneg _)))
      (by positivity)

private theorem inner_prod (hL : 1 ≤ L) (ht : t ∈ Set.Icc (-1:ℝ) 1) (s : Multiset ℂ)
    (h : ∀ a ∈ s, 1 ≤ ‖(t:ℂ)-a‖ * L^m) :
    ‖(s.map ((1:ℂ)-·)).prod‖^(m+1) ≤
      (4^(m+1))^s.card * ‖(s.map ((t:ℂ)-·)).prod‖ * ‖(trimmed L s).eval 1‖^m := by
  induction s using Multiset.induction_on with
  | empty => simp [trimmed]
  | cons a s ih =>
    have h₁ := inner hL ht a (h a (Multiset.mem_cons_self ..))
    have h₂ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [show trimmed L (a::ₘs) = factor L a * trimmed L s by simp [trimmed],
      eval_mul,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,Multiset.card_cons,pow_succ' (4^(m+1):ℝ)]
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

theorem growth (p : ℂ[X]) (hL : 1 ≤ L) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (h : ∀ a ∈ p.roots, 1 ≤ ‖(t:ℂ)-a‖ * L^m) (B : ℝ)
    (hb : ∀ z : ℂ, ‖z-1‖ = 2*L+4 → ‖p.eval z‖ ≤ B) :
    ‖p.eval 1‖^(m+1) ≤ (4^(m+1))^p.natDegree * ‖p.eval (t:ℂ)‖ * B^m := by
  have hp := IsAlgClosed.splits p
  obtain ⟨z,hz,hh⟩ := boundary (trimmed L p.roots) (2*L+4) (by linarith only [hL])
  have he : ‖p.leadingCoeff‖ * ‖(trimmed L p.roots).eval 1‖ ≤ B := by
    apply le_trans _ (hb z hz)
    rw [hp.eval_eq_prod_roots z,norm_mul]
    exact mul_le_mul_of_nonneg_left (hh.trans (outer_prod hL hz _)) (norm_nonneg _)
  have h₁ := inner_prod hL ht p.roots h
  rw [hp.eval_eq_prod_roots 1,hp.eval_eq_prod_roots (t:ℂ),norm_mul,norm_mul,mul_pow,
    hp.natDegree_eq_card_roots]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he m) (by positivity))
  rw [mul_pow,pow_succ ‖p.leadingCoeff‖]
  exact le_of_eq (by ring)

#print axioms growth

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
