import GaloisForLFunctions.HTGeometry.ConstraintRelativity.InteriorQuadrature

/-!
# Gaussian nodes for an auxiliary weight

Weight the geometric measure by a polynomial positive on the open
unit interval and nonnegative at one. A d-node positive rule at
strictly interior points is exact through degree 2d−1. The empty
rule covers the case d=0.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment

def tilted (a b : ℝ) (R : ℝ[X]) (k : ℕ) :=
  momentFunctional (M a b) (R*X^k)

theorem tilt_apply (a b : ℝ) (R P : ℝ[X]) :
    momentFunctional (tilted a b R) P = momentFunctional (M a b) (R*P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,momentFunctional_add,momentFunctional_add,hp,hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul,mul_smul_comm,
      momentFunctional_smul,momentFunctional_smul,momentFunctional_X_pow,tilted]

def Interior (R : ℝ[X]) := (∀ x : ℝ, 0 < x → x < 1 → 0 < R.eval x) ∧ 0 ≤ R.eval 1

theorem Interior.product {R S : ℝ[X]} (u : Interior R) (v : Interior S) : Interior (R*S) := by
  refine ⟨fun x hx hy => ?_,?_⟩
  · rw [eval_mul]
    exact mul_pos (u.1 x hx hy) (v.1 x hx hy)
  rw [eval_mul]
  exact mul_nonneg u.2 v.2

theorem inside_X : Interior X := ⟨fun _ h _ => by rwa [eval_X],by simp⟩

theorem inside_complement : Interior (1-X) :=
  ⟨fun _ _ h => by rw [eval_sub,eval_one,eval_X]; exact sub_pos.mpr h,by simp⟩

/-- A root at or outside an endpoint would make a strictly positive
weighted square orthogonal to one. -/
theorem gauss_interior {s : ℕ → ℝ} (hs : PositiveMomentForm s)
    (h : ∀ p R : ℝ[X], p ≠ 0 → Interior R → 0 ≤ R.eval 0 →
      0 < momentFunctional s (R*(p*p)))
    (n : ℕ) {x : ℝ} (hx : x ∈ gaussNodes s n) :
    0 < x ∧ x < 1 := by
  have hx' := (mem_gaussNodes_iff n x).mp hx
  obtain ⟨p,e⟩ := dvd_iff_isRoot.mpr (show (monicOrtho s (n+1)).IsRoot x from hx')
  have hp : p ≠ 0 := by
    intro hz
    exact monicOrtho_ne_zero _ _ (by rw [e,hz,mul_zero])
  have hd : p.degree < ((n+1 : ℕ) : WithBot ℕ) := by
    have he := natDegree_eq_of_degree_eq_some (monicOrtho_degree s (n+1))
    rw [e,natDegree_mul (X_sub_C_ne_zero x) hp,natDegree_X_sub_C] at he
    rw [degree_eq_natDegree hp]
    exact_mod_cast (show p.natDegree < n+1 by omega)
  have hz := monicOrtho_inner_eq_zero_of_degree_lt hs (n+1) (n+1) le_rfl p hd
  rw [momentInner_def,e,mul_assoc] at hz
  constructor
  · by_contra! ht
    refine (h p (X-C x) hp ⟨fun y hy _ => ?_,?_⟩ ?_).ne' hz
    · rw [eval_sub,eval_X,eval_C]
      exact sub_pos.mpr (ht.trans_lt hy)
    · rw [eval_sub,eval_X,eval_C]
      exact sub_nonneg.mpr (ht.trans zero_le_one)
    rw [eval_sub,eval_X,eval_C]
    exact sub_nonneg.mpr ht
  by_contra! ht
  have h₁ : Interior (C x-X) := by
    refine ⟨fun y _ hy => ?_,?_⟩
    · rw [eval_sub,eval_C,eval_X]
      exact sub_pos.mpr (hy.trans_le ht)
    rw [eval_sub,eval_C,eval_X]
    exact sub_nonneg.mpr ht
  have h₀ : 0 ≤ (C x-X).eval 0 := by
    rw [eval_sub,eval_C,eval_X,sub_zero]
    exact zero_le_one.trans ht
  apply (h p _ hp h₁ h₀).ne'
  rw [show (C x-X)*(p*p) = (-1:ℝ) • ((X-C x)*(p*p)) by
        rw [neg_smul,one_smul,← neg_mul,neg_sub],
    momentFunctional_smul,hz,mul_zero]

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

/-- Strict positivity on squares times a weight positive in the interior. -/
def PositiveInterior (s : ℕ → ℝ) :=
  ∀ p S : ℝ[X], p ≠ 0 → Interior S → 0 ≤ S.eval 0 →
    0 < momentFunctional s (S*(p*p))

theorem PositiveInterior.positive {s : ℕ → ℝ} (h : PositiveInterior s) : PositiveMomentForm s := by
  constructor
  intro p hp
  have e := h p 1 hp ⟨fun _ _ _ => by simp,by simp⟩ (by simp)
  simpa only [momentInner_def,one_mul] using e

theorem PositiveInterior.rule {s : ℕ → ℝ} (h : PositiveInterior s) (d : ℕ) :
    ∃ (F : Finset ℝ) (v : ℝ → ℝ), F.card = d ∧
      (∀ x ∈ F, 0 < x ∧ x < 1 ∧ 0 < v x) ∧
      ∀ j < 2*d, s j = ∑ x ∈ F, v x * x^j := by
  cases d with
  | zero => exact ⟨∅,fun _ => 0,rfl,by simp,fun _ hj => by omega⟩
  | succ n =>
    have hs := h.positive
    refine ⟨gaussNodes s n,christoffel s n,gaussNodes_card hs n,fun x hx => ?_,?_⟩
    · have he := gauss_interior hs h n hx
      exact ⟨he.1,he.2,christoffel_pos hs n x⟩
    intro j hj
    have he : (X^j : ℝ[X]).degree < ((2*n+2 : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]
      exact_mod_cast (show j < 2*n+2 by omega)
    rw [← momentFunctional_X_pow s j,momentFunctional_eq_gaussSum hs n _ he]
    simp only [eval_pow,eval_X]

include ha hu hb hv

theorem quadrature_weighted {R : ℝ[X]} (hr : Interior R) (d : ℕ) :
    ∃ (F : Finset ℝ) (v : ℝ → ℝ), F.card = d ∧
      (∀ x ∈ F, 0 < x ∧ x < 1 ∧ 0 < v x) ∧
      ∀ j < 2*d, tilted a b R j = ∑ x ∈ F, v x * x^j := by
  apply PositiveInterior.rule
  intro p S hp he _
  rw [tilt_apply,← mul_assoc]
  exact interior_test ha hu hb hv hp (hr.product he).1 (hr.product he).2

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
