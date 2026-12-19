import GaloisForLFunctions.HTGeometry.UniformObservations.Multiplicity
import GaloisForLFunctions.HTGeometry.UniformObservations.Fourier

/-!
# The two linear products of one probe rule

Leaving the interface variable free gives the ordinary matrix product
on incidence tables. Fixing the two entries and testing them on a single
point gives the entrywise product. Each has a unique bilinear extension.
On the symmetric observation algebra the transform exchanges them.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Passage

universe u v
variable {X Y Z : Type u}

def mask (A : Incidence X Y) : Matrix X Y ℂ :=
  Matrix.of fun x y => if A x y then 1 else 0

def serial [Fintype Y] (A : Incidence X Y) (B : Incidence Y Z) : Matrix X Z ℂ :=
  Matrix.of fun x z => (capacity A B x z : ℂ)

def together (A B : Incidence X Y) : Matrix X Y ℂ :=
  Matrix.of fun x y =>
    (capacity (fun (_ _ : PUnit.{u+1}) => A x y) (fun _ _ => B x y)
      PUnit.unit PUnit.unit : ℂ)

theorem serial_eq [Fintype Y] (A : Incidence X Y) (B : Incidence Y Z) :
    serial A B = mask A * mask B := by
  ext x z
  simp only [serial, Matrix.of_apply, capacity_eq, Middle, Fintype.card_subtype,
    ← sum_boole, Matrix.mul_apply, mask, ite_mul, one_mul, zero_mul, ite_and]

theorem together_eq (A B : Incidence X Y) : together A B = mask A ⊙ mask B := by
  ext x y
  simp only [together, Matrix.of_apply, capacity_eq, Middle, Fintype.card_subtype,
    ← sum_boole, sum_const, card_univ, Fintype.card_unique, one_smul, hadamard_apply,
    mask, ite_mul, one_mul, zero_mul, ite_and]

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Incidences separate linear maps since they include all single-entry tests. -/
theorem mask_ext {V : Type v} [AddCommMonoid V] [Module ℂ V]
    {F G : Matrix X Y ℂ →ₗ[ℂ] V} (h : ∀ A, F (mask A) = G (mask A)) : F = G := by
  apply LinearMap.ext
  intro M
  have single_eq (i : X) (j : Y) :
      Matrix.single i j (M i j) = M i j • mask (fun a b => i = a ∧ j = b) := by
    ext a b
    simp only [Matrix.single_apply, mask, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [matrix_eq_sum_single M]
  simp only [map_sum, single_eq, map_smul, h]

/-- There is exactly one complex bilinear product agreeing with serial probes. -/
theorem unique_serial (X Y Z : Type u) [Fintype X] [Fintype Y] [Fintype Z] :
    ∃! F : Matrix X Y ℂ →ₗ[ℂ] Matrix Y Z ℂ →ₗ[ℂ] Matrix X Z ℂ,
      ∀ A B, F (mask A) (mask B) = serial A B := by
  let prod : Matrix X Y ℂ →ₗ[ℂ] Matrix Y Z ℂ →ₗ[ℂ] Matrix X Z ℂ :=
    LinearMap.mk₂ ℂ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      (fun c M N => Matrix.mul_smul M c N)
  have eq (A : Incidence X Y) (B : Incidence Y Z) :
      prod (mask A) (mask B) = serial A B := (serial_eq A B).symm
  exact ⟨prod, eq, fun _ h => mask_ext fun A => mask_ext fun B => (h A B).trans (eq A B).symm⟩

/-- The same uniqueness holds for probes at fixed endpoints. -/
theorem unique_together (X Y : Type u) [Fintype X] [Fintype Y] :
    ∃! F : Matrix X Y ℂ →ₗ[ℂ] Matrix X Y ℂ →ₗ[ℂ] Matrix X Y ℂ,
      ∀ A B, F (mask A) (mask B) = together A B := by
  let prod : Matrix X Y ℂ →ₗ[ℂ] Matrix X Y ℂ →ₗ[ℂ] Matrix X Y ℂ :=
    LinearMap.mk₂ ℂ (· ⊙ ·) (fun a b c => add_hadamard c a b)
      (fun c M N => smul_hadamard M N c) (fun a b c => hadamard_add a b c)
      (fun c M N => hadamard_smul M N c)
  have eq (A B : Incidence X Y) : prod (mask A) (mask B) = together A B :=
    (together_eq A B).symm
  exact ⟨prod, eq, fun _ h => mask_ext fun A => mask_ext fun B => (h A B).trans (eq A B).symm⟩

variable [Nonempty X] {T : Table X} {i j : ℕ}

/-- Recover the serial support, multiplicity and joint observation together. -/
theorem observation_products (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    forced (T i) (T j) = (T (i.lcm j)).r ∧
    serial (T i) (T j) = ((i.gcd j : ℕ) : ℂ) • incidence T (i.lcm j) ∧
    together (T i) (T j) = incidence T (i.gcd j) := by
  rw [serial_eq, together_eq]
  refine ⟨?_, (h.two_products hi hj).2, (h.two_products hi hj).1⟩
  funext x y
  exact propext ((forced_iff _ _ x y).trans (h.compose_iff hi hj x y))

/-- A transform defined by normalized sector traces sends the serial product
of tests to the joint product of their transforms. -/
theorem transform_serial (h : Optimal T) (A B : Incidence X X)
    (a : Invariant (readings T) (mask A)) (b : Invariant (readings T) (mask B)) :
    transform T (serial A B) = transform T (mask A) ⊙ transform T (mask B) ∧
    (Fintype.card X : ℂ) • transform T (together A B) =
      transform T (mask A) * transform T (mask B) := by
  rw [serial_eq, together_eq]
  exact ⟨h.transform_mul a b, h.transform_hadamard a b⟩

#print axioms unique_serial
#print axioms unique_together
#print axioms observation_products
#print axioms transform_serial

end GaloisForLFunctions.HTGeometry.UniformObservations.Passage
