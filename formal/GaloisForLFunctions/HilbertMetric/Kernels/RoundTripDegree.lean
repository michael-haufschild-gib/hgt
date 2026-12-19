import GaloisForLFunctions.HilbertMetric.Kernels.DiagramFactorization

/-!
# Round trips measure polynomial degree

If a change of frame is nonzero at collision, its shift is minimal.
For transitions between two labels the reverse map is the reversed
transpose, with the round-trip delay as the exact degree whenever the
reverse map is nonzero at zero.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {A B U V : PolyMatrix ι ι} {n m : ℕ}

theorem Based.minimal (a : Based A) (e : A*U = (X:ℝ[X])^m • B)
    (hu : atScale 0 U ≠ 0) (f : A*V = (X:ℝ[X])^n • B) : m ≤ n := by
  by_contra! hl
  have he : U = (X:ℝ[X])^(m-n) • V := by
    apply a.cancel
    rw [e,mul_smul_comm,f,← mul_smul,← pow_add,Nat.sub_add_cancel hl.le]
  apply hu
  rw [he,scale_smul,eval_pow,eval_X,zero_pow (Nat.sub_ne_zero_of_lt hl),zero_smul]

theorem Based.degree (a : Based A) (e : A * B = (X:ℝ[X])^m • (1:PolyMatrix ι ι))
    (hb : atScale 0 B ≠ 0) (n : ℕ) : (∀ i j, (A i j).natDegree ≤ n) ↔ m ≤ n := by
  rw [← a.precision]
  constructor
  · intro h
    have he := columns_basis a h
    have f := frame_complete n (columns A)
    rw [he] at f
    exact a.minimal e hb f
  · intro hm
    apply columns_depth (B := (X:ℝ[X])^(n-m) • B)
    rw [mul_smul_comm,e,← mul_smul,← pow_add,Nat.sub_add_cancel hm]

namespace Diagram

variable {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}

theorem round_trip (h : Diagram N d S) (i j : κ) :
    S i j * S j i = (X:ℝ[X])^(d i j + d j i) • (1:PolyMatrix ι ι) := by
  rw [h.compose,h.diagonal,Nat.sub_zero,h.identity]

theorem reverse (h : Diagram N d S) (i j : κ) :
    Reverses (d i j + d j i) (S i j)ᵀ (S j i) := by
  intro t ht
  rw [(h.normalized i j).quotient (h.round_trip i j) ht,scale_smul,eval_pow,eval_X,scale_one,
    Matrix.mul_smul,mul_one,scale_transpose]

theorem degree (h : Diagram N d S) (i j : κ) (hb : atScale 0 (S j i) ≠ 0) (n : ℕ) :
    (∀ a b, (S i j a b).natDegree ≤ n) ↔ d i j + d j i ≤ n :=
  (h.normalized i j).degree (h.round_trip i j) hb n

theorem transition_family (h : Diagram N d S) (i j : κ) :
    frame (d i j + d j i) (columns (S i j)) = S i j :=
  columns_basis (h.normalized _ _) (columns_depth (h.round_trip i j))

end Diagram

end
end HilbertMetric.PolynomialFrame
