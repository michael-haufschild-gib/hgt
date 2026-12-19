import GaloisForLFunctions.HilbertMetric.Kernels.ProductMetric
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reciprocal polynomial metrics

A real symmetric matrix polynomial of degree ≤ 2N is considered on
the punctured line. The two conditions are positivity and inversion
under parameter inversion. A second polynomial recording the behaviour
at infinity makes the degree constraint symmetric in the two ends.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

theorem off_zero {p q : ℝ[X]} (h : ∀ t : ℝ, t ≠ 0 → eval t p = eval t q) : p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Ioi_infinite (0:ℝ)).mono fun t ht => h t (ne_of_gt ht))

theorem scale_ext {G H : PolyMatrix ι κ} (h : ∀ t : ℝ, t ≠ 0 → atScale t G = atScale t H) :
    G = H := by
  apply Matrix.ext
  intro i j
  exact off_zero fun t ht => congrArg (fun A : Matrix ι κ ℝ => A i j) (h t ht)

theorem reflected {p : ℝ[X]} (hp : p.natDegree ≤ N) {t : ℝ} (ht : t ≠ 0) :
    eval t (reflect N p) = t^N * eval t⁻¹ p := by
  letI := invertibleOfNonzero (inv_ne_zero ht)
  have he := eval₂_reflect_mul_pow (RingHom.id ℝ) t⁻¹ N p hp
  rw [eval₂_id,eval₂_id,invOf_eq_inv,inv_inv,inv_pow] at he
  rw [← he,mul_comm (t^N),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_one]

theorem bound_degree {p q : ℝ[X]}
    (h : ∀ t : ℝ, t ≠ 0 → eval t q = t^N * eval t⁻¹ p) : p.natDegree ≤ N := by
  by_contra! hn
  have he : p.reverse = X^(p.natDegree - N) * q := by
    apply off_zero
    intro t ht
    rw [eval_mul,eval_pow,eval_X,h t ht,← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le]
    exact reflected le_rfl ht
  have hz : p.leadingCoeff = 0 := by
    rw [← coeff_zero_reverse,coeff_zero_eq_eval_zero,he,eval_mul,eval_pow,eval_X,
      zero_pow (Nat.sub_ne_zero_of_lt hn),zero_mul]
  have hp : p ≠ 0 := by intro e;rw [e,natDegree_zero] at hn;omega
  exact leadingCoeff_ne_zero.mpr hp hz

def Reverses (N : ℕ) (G H : PolyMatrix ι κ) :=
  ∀ t : ℝ, t ≠ 0 → atScale t H = t^N • atScale t⁻¹ G

theorem degree_iff (N : ℕ) (G : PolyMatrix ι κ) :
    (∀ i j, (G i j).natDegree ≤ N) ↔ ∃ H, Reverses N G H := by
  constructor
  · intro h
    refine ⟨G.map (reflect N),fun t ht => Matrix.ext fun i j => ?_⟩
    exact reflected (h i j) ht
  · rintro ⟨H,h⟩ i j
    exact bound_degree (q := H i j) fun t ht =>
      congrArg (fun A : Matrix ι κ ℝ => A i j) (h t ht)

theorem scale_smul (p : ℝ[X]) (G : PolyMatrix ι κ) (t : ℝ) :
    atScale t (p • G) = eval t p • atScale t G :=
  Matrix.ext fun _ _ => eval_mul

theorem scale_transpose (G : PolyMatrix ι κ) (t : ℝ) :
    atScale t Gᵀ = (atScale t G)ᵀ := rfl

theorem scale_mul {ν : Type*} [Fintype κ] (A : PolyMatrix ι κ) (B : PolyMatrix κ ν)
    (t : ℝ) : atScale t (A*B) = atScale t A * atScale t B := Matrix.map_mul

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem scale_one (t : ℝ) : atScale t (1:PolyMatrix ι ι) = 1 := by
  rw [atScale,Matrix.map_one _ (map_zero _) (map_one _)]

/-- Positivity is imposed only off zero. At zero the form can degenerate. -/
def Positive (G : PolyMatrix ι ι) :=
  ∀ t : ℝ, t ≠ 0 → ∀ x, 0 ≤ form G t x

def Reciprocal (N : ℕ) (G : PolyMatrix ι ι) :=
  Gᵀ = G ∧ Positive G ∧ (∀ t : ℝ, t ≠ 0 → atScale t G * atScale t⁻¹ G = 1) ∧
    (∀ i j, (G i j).natDegree ≤ 2 * N)

theorem unit_value {G : PolyMatrix ι ι} (h : Reciprocal N G) : atScale 1 G = 1 := by
  have he := h.2.2.1 1 one_ne_zero
  rw [inv_one] at he
  apply Matrix.mulVec_injective
  funext x
  let v := atScale 1 G *ᵥ x - x
  have hv : atScale 1 G *ᵥ v = -v := by
    unfold v
    rw [mulVec_sub,mulVec_mulVec,he,one_mulVec,neg_sub]
  have hz : 0 ≤ v ⬝ᵥ (atScale 1 G *ᵥ v) := h.2.1 1 one_ne_zero v
  rw [hv,dotProduct_neg,neg_nonneg] at hz
  have hp : 0 ≤ v ⬝ᵥ v := by rw [← size_sq_real];exact sq_nonneg _
  rw [one_mulVec]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm hz hp))

theorem reciprocal_zero {G : PolyMatrix ι ι} (h : Reciprocal 0 G) : G = 1 := by
  have he (t : ℝ) : atScale t G = atScale 1 G := by
    ext i j
    have hd := h.2.2.2 i j
    rw [mul_zero] at hd
    change eval t (G i j) = eval 1 (G i j)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C,eval_C]
  exact scale_ext fun t _ => by rw [he,unit_value h,scale_one]

end
end HilbertMetric.PolynomialFrame
