import GaloisForLFunctions.HTGeometry.UniformObservations.LocalAmplitude

/-!
# Passing from recovered pairs to amplitudes

Coordinates are quotient names of the binary response. Each point has
both names and all mixed pairs occur exactly once. Contracting the
two ordered answers against the conjugate of the second input gives
the rectangular ternary product in these coordinates. Its diagonal
is the original unordered return.
-/

open Finset Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E : Type*} {N : Set (Set E)} {m n : E → E → E}

namespace Binary.Responds

variable (h : Responds N m)

def chart : E ≃ h.roles.L × h.roles.R := Equiv.ofBijective h.roles.mark (by
  refine ⟨h.roles.separates,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨x,rfl⟩ := h.roles.row_onto i
  obtain ⟨y,rfl⟩ := h.roles.col_onto j
  exact ⟨m x y,Prod.ext (Quotient.sound (h.incident x y).1).symm
    (Quotient.sound (h.incident x y).2).symm⟩)

theorem chart_eq (x : E) : h.chart x = (h.roles.row x,h.roles.col x) := rfl

theorem chart_mix (x y : E) : h.chart (m x y) = (h.roles.row x,h.roles.col y) :=
  Prod.ext (Quotient.sound (h.incident x y).1).symm (Quotient.sound (h.incident x y).2).symm

/-- The original amplitude function, indexed by the two recovered names. -/
def matrix (z : E → ℂ) : Matrix h.roles.L h.roles.R ℂ := of fun i j => z (h.chart.symm (i,j))

theorem matrix_at (z : E → ℂ) (x : E) :
    h.matrix z (h.roles.row x) (h.roles.col x) = z x :=
  congrArg z (h.chart.symm_apply_apply x)

theorem matrix_mix (z : E → ℂ) (x y : E) :
    h.matrix z (h.roles.row x) (h.roles.col y) = z (m x y) := by
  rw [matrix,of_apply,← h.chart_mix,h.chart.symm_apply_apply]

theorem matrix_injective : Function.Injective h.matrix := by
  intro z w e
  funext x
  rw [← h.matrix_at z x,← h.matrix_at w x,e]

theorem matrix_onto : Function.Surjective h.matrix := by
  intro A
  refine ⟨fun x => A (h.chart x).1 (h.chart x).2,?_⟩
  apply Matrix.ext
  intro i j
  simp only [matrix,of_apply,h.chart.apply_symm_apply]

theorem matrix_zero : h.matrix 0 = 0 := rfl

end Binary.Responds

variable [Fintype E]

/-- An ordered contraction directly on functions on the untyped set. -/
def contract (m : E → E → E) (A B C : E → ℂ) (x : E) :=
  ∑ y, A (m x y) * conj (B y) * C (m y x)

theorem reverse_contract (m : E → E → E) (A B C : E → ℂ) :
    contract (Binary.reverse m) A B C = contract m C B A := by
  funext x
  apply sum_congr rfl
  intro y _
  unfold Binary.reverse
  ac_rfl

namespace Binary.Responds

variable (h : Responds N m)

theorem contract_matrix (A B C : E → ℂ) :
    h.matrix (contract m A B C) = triple (h.matrix A) (h.matrix B) (h.matrix C) := by
  apply Matrix.ext
  intro i j
  obtain ⟨x,rfl⟩ := h.roles.row_onto i
  obtain ⟨y,rfl⟩ := h.roles.col_onto j
  let f := fun p : h.roles.L × h.roles.R =>
    h.matrix A (h.roles.row x) p.2 * conj (h.matrix B p.1 p.2) * h.matrix C p.1 (h.roles.col y)
  rw [h.matrix_mix,contract]
  trans ∑ p, f p
  · apply Fintype.sum_equiv h.chart
    intro t
    rw [(h.collapse _ _ _).1,(h.collapse _ _ _).2]
    simp only [f,h.chart_eq,h.matrix_at,h.matrix_mix]
  rw [Fintype.sum_prod_type,triple,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  simp only [f,Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply,Complex.star_def]

include h in
theorem contract_diag (z : E → ℂ) : contract m z z z = echo N z := by
  funext x
  rw [signal_echo,contract]
  apply sum_congr rfl
  intro y _
  rw [h.signal_eq,mul_right_comm]

theorem echo_matrix (z : E → ℂ) : h.matrix (echo N z) = cube (h.matrix z) := by
  rw [← h.contract_diag,h.contract_matrix,cube]

include h in
theorem associative_contraction (A B C D F : E → ℂ) :
    contract m (contract m A B C) D F = contract m A B (contract m C D F) ∧
    contract m (contract m A B C) D F = contract m A (contract m D C B) F := by
  constructor <;> apply h.matrix_injective <;>
    simp only [h.contract_matrix,triple,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]

include h in
theorem ordered_choices (g : Responds N n) :
    contract n = contract m ∨ contract n = fun A B C => contract m C B A := by
  rcases h.classification g with rfl|rfl
  · exact .inl rfl
  exact .inr (funext fun A => funext fun B => funext fun C => reverse_contract _ A B C)

#print axioms chart
#print axioms matrix_injective
#print axioms matrix_onto
#print axioms contract_matrix
#print axioms echo_matrix
#print axioms associative_contraction
#print axioms ordered_choices

end Binary.Responds

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
