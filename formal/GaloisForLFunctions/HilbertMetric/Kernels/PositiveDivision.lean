import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalFrame

/-!
# Removing a double zero from a positive matrix

If a symmetric polynomial matrix vanishes at zero and is positive
on both sides, it is divisible by X². Positivity passes to the quotient.
This supplies the division at each of the two ends of a reciprocal
matrix without any diagonalization hypothesis.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology

theorem divide_X {G : PolyMatrix ι κ} (hg : atScale 0 G = 0) :
    ∃ H : PolyMatrix ι κ, G = (X : ℝ[X]) • H := by
  have hd (i : ι) (j : κ) : X ∣ G i j := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact congrArg (fun M : Matrix ι κ ℝ => M i j) hg
  choose H hH using hd
  exact ⟨Matrix.of H,Matrix.ext hH⟩

theorem sym_of_smul {G : PolyMatrix ι ι} {p : ℝ[X]} (hp : p ≠ 0)
    (h : (p • G)ᵀ = p • G) : Gᵀ = G := by
  rw [transpose_smul] at h
  exact Matrix.ext fun i j => mul_left_cancel₀ hp
    (congrArg (fun M : PolyMatrix ι ι => M i j) h)

variable [Fintype ι] {G H : PolyMatrix ι ι}

theorem form_smul (p : ℝ[X]) (G : PolyMatrix ι ι) (t : ℝ) (x : ι → ℝ) :
    form (p • G) t x = eval t p * form G t x := by
  rw [form,scale_smul,smul_mulVec,dotProduct_smul,form,smul_eq_mul]

theorem form_continuous (G : PolyMatrix ι ι) (x : ι → ℝ) :
    Continuous (fun t => form G t x) := by
  change Continuous (fun t => ∑ i, x i * ∑ j, eval t (G i j) * x j)
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_finsetSum _ fun j _ => (G i j).continuous.mul continuous_const)

theorem form_congruence (B G : PolyMatrix ι ι) (t : ℝ) (x : ι → ℝ) :
    form (B*G*Bᵀ) t x = form G t (x ᵥ* atScale t B) := by
  rw [form,scale_mul,scale_mul,scale_transpose,← mulVec_mulVec,← mulVec_mulVec,
    mulVec_transpose,dotProduct_mulVec,form]

theorem Positive.congruence (h : Positive G) (B : PolyMatrix ι ι) :
    Positive (B*G*Bᵀ) := by
  intro t ht x
  rw [form_congruence]
  exact h _ ht _

theorem Positive.remove_square (h : Positive ((X:ℝ[X])^2 • G)) : Positive G := by
  intro t ht x
  have hx := h t ht x
  rw [form_smul,eval_pow,eval_X] at hx
  exact nonneg_of_mul_nonneg_right hx (sq_pos_of_ne_zero ht)

theorem Positive.first_zero (h : Positive ((X:ℝ[X]) • G)) (x : ι → ℝ) : form G 0 x = 0 := by
  have hn (t : ℝ) (ht : t ≠ 0) : 0 ≤ t * form G t x := by
    simpa only [form_smul,eval_X] using h t ht x
  have hc := (form_continuous G x).tendsto 0
  apply le_antisymm
  · apply le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonpos_of_mul_nonneg_right (hn _ (ne_of_lt ht)) ht
  · apply ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonneg_of_mul_nonneg_right (hn _ (ne_of_gt ht)) ht

variable [DecidableEq ι]

theorem double_zero (hs : Gᵀ = G) (hp : Positive G) (hz : atScale 0 G = 0) :
    ∃ H, G = (X:ℝ[X])^2 • H ∧ (H:PolyMatrix ι ι)ᵀ = H ∧ Positive H := by
  obtain ⟨B,rfl⟩ := divide_X hz
  have hb := sym_of_smul X_ne_zero hs
  have h0 : atScale 0 B = 0 := by
    ext i j
    have hh := polarize hb 0 i j
    rw [hp.first_zero,hp.first_zero,hp.first_zero,zero_add,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  obtain ⟨H,rfl⟩ := divide_X h0
  rw [← mul_smul,← sq] at hp
  exact ⟨H,by rw [← mul_smul,sq],sym_of_smul X_ne_zero hb,hp.remove_square⟩

/-- Remove a square after a change of coordinates annihilating the
initial range. -/
theorem reduce_positive (hs : Gᵀ = G) (hp : Positive G) {B : PolyMatrix ι ι}
    (hb : Bᵀ = B) (hz : atScale 0 B * atScale 0 G = 0) :
    ∃ H, B*G*B = (X:ℝ[X])^2 • H ∧ Hᵀ = H ∧ Positive H := by
  apply double_zero
  · rw [transpose_mul,transpose_mul,hb,hs,Matrix.mul_assoc]
  · simpa only [hb] using hp.congruence B
  · rw [scale_mul,scale_mul,hz,zero_mul]

end
end HilbertMetric.PolynomialFrame
