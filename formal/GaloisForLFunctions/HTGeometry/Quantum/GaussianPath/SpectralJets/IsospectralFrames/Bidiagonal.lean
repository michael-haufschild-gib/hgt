import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.SmoothFrame
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Response

/-! # Two ordered frames realize a lower bidiagonal singular-value pencil -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K : ℕ}

/-- Even and odd weighted monomials in the positive singular values. -/
def evenRows (d w : Fin K → ℝ) : Square K :=
  (vandermonde (fun k => d k ^ 2))ᵀ * diagonal (fun k => √(w k))

def oddRows (d w : Fin K → ℝ) := evenRows d w * diagonal d

def transfer (A B : Square K) (a : Fin K → ℝ) :=
  frame A * diagonal a * (frame B)ᵀ

def jacobi (d w : Fin K → ℝ) := transfer (evenRows d w) (oddRows d w) d

theorem even_entry (d w : Fin K → ℝ) (i j : Fin K) :
    evenRows d w i j = (d j ^ 2)^i.val * √(w j) := by
  rw [evenRows,mul_diagonal,transpose_apply,vandermonde_apply]

theorem odd_entry (d w : Fin K → ℝ) (i j : Fin K) :
    oddRows d w i j = (d j ^ 2)^i.val * √(w j) * d j := by
  rw [oddRows,mul_diagonal,even_entry]

theorem det_even {d w : Fin K → ℝ} (hi : Function.Injective fun i => d i ^ 2)
    (hw : ∀ i, 0 < w i) : (evenRows d w).det ≠ 0 := by
  rw [evenRows,det_mul,det_transpose,det_diagonal]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hi)
    (prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hw i)).ne')

theorem det_odd {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) :
    (oddRows d w).det ≠ 0 := by
  rw [oddRows,det_mul,det_diagonal]
  exact mul_ne_zero (det_even hi hw) (prod_ne_zero_iff.mpr fun i _ => (hd i).ne')

/-- Forward substitution preserves a vanishing upper band. -/
private theorem band {A M : Square K} (ha : A.det ≠ 0) (b : ℕ)
    (h : ∀ i j : Fin K, i.val + b < j.val → (lower A * M) i j = 0)
    (i j : Fin K) : i.val + b < j.val → M i j = 0 := by
  apply wellFounded_lt.induction i
  intro i ih hij
  have he := h i j hij
  rw [Matrix.mul_apply,sum_eq_single i] at he
  · exact (mul_eq_zero.mp he).resolve_left (lower_diag_ne ha i)
  · intro k _ hk
    rcases hk.lt_or_gt with hki|hik
    · rw [ih k hki (by omega),mul_zero]
    · rw [lower_zero A hik,zero_mul]
  · simp

theorem lower_transfer {A : Square K} (B : Square K) (a : Fin K → ℝ) (ha : A.det ≠ 0) :
    lower A * transfer A B a = A * diagonal a * (frame B)ᵀ := by
  rw [transfer,←Matrix.mul_assoc,←Matrix.mul_assoc,lower_frame ha]

theorem transpose_transfer (A B : Square K) (a : Fin K → ℝ) :
    (transfer A B a)ᵀ = transfer B A a := by
  simp only [transfer,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

/-- Multiplication by d sends each even row to the corresponding odd row
and every nonterminal odd row to the next even row. -/
theorem jacobi_band {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) (i j : Fin K)
    (h : i.val < j.val ∨ j.val + 1 < i.val) : jacobi d w i j = 0 := by
  rcases h with h|h
  · refine band (M := jacobi d w) (det_even hi hw) 0 ?_ i j h
    intro l k hlk
    rw [jacobi,lower_transfer _ _ (det_even hi hw)]
    exact lower_zero (oddRows d w) (i := l) (j := k) hlk
  · change (jacobi d w)ᵀ j i = 0
    rw [jacobi,transpose_transfer]
    refine band (det_odd hd hi hw) 1 ?_ j i h
    intro l k hlk
    let p : Fin K := ⟨l.val+1,hlk.trans k.isLt⟩
    rw [lower_transfer _ _ (det_odd hd hi hw)]
    have hp (m : Fin K) : (oddRows d w * diagonal d) l m = evenRows d w p m := by
      rw [mul_diagonal,odd_entry,even_entry,show p.val = l.val+1 from rfl,pow_succ]
      ring
    rw [Matrix.mul_apply]
    simp_rw [hp]
    exact lower_zero (evenRows d w) (i := p) (j := k) hlk

#print axioms jacobi_band
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
