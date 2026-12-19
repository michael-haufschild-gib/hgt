import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnTrace

/-!
# Sharp range of the scalar on rectangular matrices

Subtract the average diagonal from the smaller endpoint matrix.
Its squared length measures the exact gap in the lower bound.
An injection into the larger side gives an attaining matrix.
-/

open Finset Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

variable {X Y : Type*} [Fintype X] [Fintype Y]

def weight (A : Matrix X Y ℂ) := ∑ i, ∑ j, normSq (A i j)

theorem trace_weight (A : Matrix X Y ℂ) : (A*Aᴴ).trace = (weight A : ℂ) := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    mul_conj,weight,Complex.ofReal_sum]

theorem weight_nonneg (A : Matrix X Y ℂ) : 0 ≤ weight A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem weight_zero (A : Matrix X Y ℂ) : weight A = 0 ↔ A = 0 := by
  rw [weight,sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg fun _ _ => normSq_nonneg _)]
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _),
    normSq_eq_zero,mem_univ,forall_const]
  exact ⟨fun e => Matrix.ext e,fun e i j => by rw [e]; rfl⟩

theorem weight_adjoint (A : Matrix X Y ℂ) : weight Aᴴ = weight A := by
  rw [← ofReal_inj,← trace_weight,← trace_weight,conjTranspose_conjTranspose,trace_mul_comm]

theorem moment_adjoint (A : Matrix X Y ℂ) : moment Aᴴ = moment A := by
  rw [moment,moment,conjTranspose_conjTranspose,squareTrace,squareTrace,
    ← Matrix.mul_assoc,trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

/-- Clearing the denominator permits the empty side as well. -/
def spread (A : Matrix X Y ℂ) :=
  (Fintype.card X : ℂ) • (A*Aᴴ) - (weight A : ℂ) • (1 : Matrix X X ℂ)

theorem spread_adjoint (A : Matrix X Y ℂ) : (spread A)ᴴ = spread A := by
  simp only [spread,conjTranspose_sub,conjTranspose_smul,Complex.star_def,conj_natCast,
    conj_ofReal,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one]

theorem scaled_square (P : Matrix X X ℂ) (a : ℂ) :
    squareTrace (a • P) = a^2 * squareTrace P := by
  rw [squareTrace,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,squareTrace,pow_two,mul_assoc]

theorem spread_trace (A : Matrix X Y ℂ) :
    (weight (spread A) : ℂ) =
      ((Fintype.card X : ℝ) : ℂ) * (((Fintype.card X : ℝ) : ℂ) * moment A -
        ((weight A ^ 2 : ℝ) : ℂ)) := by
  have w : (weight (spread A) : ℂ) = squareTrace (spread A) := by
    rw [← trace_weight,spread_adjoint,squareTrace]
  rw [w,spread,minus,scaled_square,scaled_square,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,trace_weight,
    show squareTrace (1 : Matrix X X ℂ) = (Fintype.card X : ℂ) by
      rw [squareTrace,Matrix.one_mul,trace_one],
    ← moment,Complex.ofReal_natCast,Complex.ofReal_pow]
  ring

/-- The deviation from equality is a sum of squares over the smaller endpoint
when the rows are the smaller side. The identity holds for either orientation. -/
theorem exact_gap (A : Matrix X Y ℂ) :
    weight (spread A) =
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (moment A).re - weight A ^ 2) := by
  have u := congrArg Complex.re (spread_trace A)
  simpa only [mul_re,sub_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using u

theorem lower [Nonempty X] (A : Matrix X Y ℂ) :
    weight A ^ 2 ≤ (Fintype.card X : ℝ) * (moment A).re := by
  have pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have u := weight_nonneg (spread A)
  rwa [exact_gap,mul_nonneg_iff_of_pos_left pos,sub_nonneg] at u

theorem lower_eq [Nonempty X] (A : Matrix X Y ℂ) :
    weight A ^ 2 = (Fintype.card X : ℝ) * (moment A).re ↔
      (Fintype.card X : ℂ) • (A*Aᴴ) = (weight A : ℂ) • (1 : Matrix X X ℂ) := by
  have pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := weight_zero (spread A)
  rw [exact_gap,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,spread,sub_eq_zero] at e
  exact eq_comm.trans e

theorem lower_min [Nonempty X] [Nonempty Y] (A : Matrix X Y ℂ) :
    weight A ^ 2 ≤ (min (Fintype.card X) (Fintype.card Y) : ℕ) * (moment A).re := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with h|h
  · rw [min_eq_left h]
    exact lower A
  rw [min_eq_right h,← weight_adjoint A,← moment_adjoint A]
  exact lower Aᴴ

def placement (f : X ↪ Y) : Matrix X Y ℂ := Matrix.of fun i j => if j = f i then 1 else 0

omit [Fintype X] in
theorem placement_rows (f : X ↪ Y) : placement f * (placement f)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,placement,Matrix.of_apply,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,apply_ite star,star_one,star_zero,
    f.injective.eq_iff,Matrix.one_apply]

theorem placement_attains (f : X ↪ Y) :
    weight (placement f) = (Fintype.card X : ℝ) ∧
    (moment (placement f)).re = (Fintype.card X : ℝ) := by
  constructor
  · rw [← ofReal_inj,← trace_weight,placement_rows,trace_one,Complex.ofReal_natCast]
  rw [moment,placement_rows,squareTrace,Matrix.one_mul,trace_one,natCast_re]

/-- At the smallest possible ratio, both readings equal the smaller dimension. -/
theorem attained (X Y : Type*) [Fintype X] [Fintype Y] :
    ∃ A : Matrix X Y ℂ, weight A = (min (Fintype.card X) (Fintype.card Y) : ℕ) ∧
      (moment A).re = (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with h|h
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    rw [min_eq_left h]
    exact ⟨placement f,placement_attains f⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  rw [min_eq_right h]
  refine ⟨(placement f)ᴴ,?_⟩
  rw [weight_adjoint,moment_adjoint]
  exact placement_attains f

#print axioms exact_gap
#print axioms lower_eq
#print axioms lower_min
#print axioms attained

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
