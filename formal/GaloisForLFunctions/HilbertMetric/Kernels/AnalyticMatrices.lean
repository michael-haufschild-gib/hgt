import GaloisForLFunctions.HilbertMetric.Kernels.ColumnFamilies
import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalReduction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic matrices at a collision

All analytic and positivity tests concern a neighbourhood of zero.
The quadratic form may be singular at the centre. Entrywise divided
differences keep analyticity and divide by the parameter exactly
on matrices vanishing at zero.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

abbrev Path (ι : Type*) := ℝ → Matrix ι ι ℝ

def Entries (G : Path ι) := ∀ i j, AnalyticAt ℝ (fun t => G t i j) 0

def Nonnegative [Fintype ι] (G : Path ι) :=
  ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t)ᵀ = G t ∧ ∀ x, 0 ≤ x ⬝ᵥ (G t *ᵥ x)

def evals (A : PolyMatrix ι ι) : Path ι := fun t => atScale t A

def difference (G : Path ι) : Path ι :=
  fun t => Matrix.of fun i j => dslope (fun z => G z i j) 0 t

variable {G H : Path ι}

theorem polynomial (p : ℝ[X]) : AnalyticAt ℝ (fun t => eval t p) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.fun_add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.fun_mul (analyticAt_id.fun_pow n)

theorem entries (A : PolyMatrix ι ι) : Entries (evals A) :=
  fun i j => polynomial (A i j)

theorem Entries.difference (g : Entries G) : Entries (difference G) := by
  intro i j
  obtain ⟨p,hp⟩ := g i j
  exact hp.has_fpower_series_dslope_fslope.analyticAt

theorem divide (hz : G 0 = 0) (t : ℝ) : t • difference G t = G t := by
  ext i j
  have h := sub_smul_dslope (fun z => G z i j) 0 t
  rw [sub_zero,hz,Matrix.zero_apply,sub_zero] at h
  exact h

variable [Fintype ι]

theorem Entries.mul (g : Entries G) (h : Entries H) :
    Entries (fun t => G t * H t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (g i k).fun_mul (h k j)

theorem Entries.quadratic (g : Entries G) (v : ι → ℝ) :
    AnalyticAt ℝ (fun t => v ⬝ᵥ (G t *ᵥ v)) 0 := by
  change AnalyticAt ℝ (fun t => ∑ i, v i * ∑ j, G t i j * v j) 0
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_sum _ fun j _ => (g i j).fun_mul analyticAt_const)

theorem Nonnegative.congruence (h : Nonnegative G) (B : Path ι) :
    Nonnegative (fun t => B t * G t * (B t)ᵀ) := by
  filter_upwards [h] with t ht
  constructor
  · rw [transpose_mul,transpose_mul,transpose_transpose,ht.1,Matrix.mul_assoc]
  · intro x
    rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_transpose,dotProduct_mulVec]
    exact ht.2 _

theorem linear_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 ≤ t * f t) : f 0 = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono (nhdsLT_le_nhdsNE 0)] with t ht hp
    exact nonpos_of_mul_nonneg_right hp ht
  · apply ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono (nhdsGT_le_nhdsNE 0)] with t ht hp
    exact nonneg_of_mul_nonneg_right hp ht

end LocalGram

end
end HilbertMetric.PolynomialFrame
