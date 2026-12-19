import GaloisForLFunctions.HilbertMetric.Kernels.ComplementaryFrames

/-!
# Recovering complementary families from transition matrices

For each target i take the sum of the column families of the incoming
matrices, shifted to the same precision N. The triangle relation
intertwines these sums. Normalization upgrades equality of column
families to equality of matrices.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

/-- Relations on prescribed polynomial matrices and a bounded table of delays. -/
structure Diagram (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) : Prop where
  bound : ∀ i j, d i j ≤ N
  diagonal : ∀ i, d i i = 0
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  normalized : ∀ i j, Based (S i j)
  identity : ∀ i, S i i = 1
  compose : ∀ i j k, S i j * S j k = (X:ℝ[X])^(d i j + d j k - d i k) • S i k

namespace Diagram

variable {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}

/-- Sum of the incoming column families after shifting their powers to N. -/
def incoming (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (i : κ) : Family ι :=
  ⨆ j, columns ((X:ℝ[X])^(N - d i j) • S i j)

theorem depth (h : Diagram N d S) (i : κ) : Depth N (incoming N d S i) := by
  refine ⟨stable_sum _,fun x => ?_⟩
  unfold incoming
  refine Submodule.mem_iSup_of_mem i ((column_family _ _).mpr ⟨x,?_⟩)
  rw [h.identity,h.diagonal,Nat.sub_zero,smul_mulVec,one_mulVec]

theorem align (h : Diagram N d S) (i j k : κ) :
    S i j * ((X:ℝ[X])^(N-d j k) • S j k) =
      ((X:ℝ[X])^(d i j) • (1:PolyMatrix ι ι)) * ((X:ℝ[X])^(N-d i k) • S i k) := by
  have ht := h.triangle i j k
  have ha := h.bound j k
  have hb := h.bound i k
  rw [mul_smul_comm,h.compose,← mul_smul,← pow_add,smul_mul_assoc,one_mul,← mul_smul,← pow_add]
  congr 2
  omega

theorem transport (h : Diagram N d S) (i j : κ) :
    send (S i j) (incoming N d S j) =
      send ((X:ℝ[X])^(d i j) • (1:PolyMatrix ι ι)) (incoming N d S i) := by
  unfold incoming
  rw [send_iSup,send_iSup]
  exact iSup_congr fun k => by rw [send_columns,send_columns,h.align]

theorem interlace (h : Diagram N d S) (i j : κ) :
    S i j * frame N (incoming N d S j) =
      (X:ℝ[X])^(d i j) • frame N (incoming N d S i) := by
  apply ((h.normalized i j).mul (based_frame _ _)).eq_columns ((based_frame _ _).delay _)
  have e := h.transport i j
  rw [← frame_columns (h.depth j),← frame_columns (h.depth i),
    send_columns,send_columns,smul_mul_assoc,one_mul] at e
  exact e

end Diagram

end
end HilbertMetric.PolynomialFrame
