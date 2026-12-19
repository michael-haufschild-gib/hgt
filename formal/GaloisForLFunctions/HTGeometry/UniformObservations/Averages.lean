import GaloisForLFunctions.HTGeometry.UniformObservations.PointMaps
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The averaging operators of unlabelled observations

The incidence matrices multiply by counting intermediate points. After
normalization and indexing by the number of distinguishable classes, the
averages multiply by greatest common divisor. Their traces count classes.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*}

def incidence (T : Table X) (i : ℕ) : Matrix X X ℂ :=
  Matrix.of fun x y => if T i x y then 1 else 0

def average (T : Table X) (i : ℕ) : Matrix X X ℂ :=
  (i : ℂ)⁻¹ • incidence T i

theorem incidence_hermitian (T : Table X) (i : ℕ) : (incidence T i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  have symm : T i y x ↔ T i x y := ⟨(T i).iseqv.symm, (T i).iseqv.symm⟩
  simp only [incidence, Matrix.of_apply, symm, apply_ite star, star_one, star_zero]

theorem average_hermitian (T : Table X) (i : ℕ) : (average T i).IsHermitian := by
  unfold average Matrix.IsHermitian
  rw [conjTranspose_smul, star_inv₀, star_natCast, (incidence_hermitian T i).eq]

variable [Fintype X] [Nonempty X] {T : Table X} {i j : ℕ}

theorem Optimal.incidence_mul (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    incidence T i * incidence T j = ((i.gcd j : ℕ) : ℂ) • incidence T (i.lcm j) := by
  ext x y
  have e : paths (T i) (T j) x y =
      univ.filter fun z => T i x z ∧ T j z y := by
    ext z
    simp only [mem_paths, mem_filter, mem_univ, true_and]
  simp only [Matrix.mul_apply, Matrix.smul_apply, incidence, Matrix.of_apply, smul_eq_mul,
    ite_mul, one_mul, zero_mul, ← ite_and, Finset.sum_boole]
  rw [← e, h.path_count hi hj]
  split <;> simp

theorem Optimal.average_mul (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    average T i * average T j = average T (i.lcm j) := by
  have hg : ((i.gcd j : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left j (h.uniform hi).pos).ne'
  rw [average, average, Matrix.smul_mul, Matrix.mul_smul, h.incidence_mul hi hj,
    smul_smul, smul_smul, average]
  congr 1
  rw [← mul_inv, ← Nat.cast_mul, ← Nat.lcm_mul_gcd, Nat.cast_mul, mul_inv,
    mul_assoc, inv_mul_cancel₀ hg, mul_one]

variable {n : ℕ}

theorem complement_order (hn : 0 < n) (hi : i ∣ n) (hj : j ∣ n) :
    n / i ∣ n / j ↔ j ∣ i := by
  have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hi) hn
  rw [Nat.dvd_div_iff_mul_dvd hj]
  conv_lhs => rhs; rw [← Nat.mul_div_cancel' hi]
  exact Nat.mul_dvd_mul_iff_right pos

theorem complement_meet (hn : 0 < n) (hi : i ∣ n) (hj : j ∣ n) :
    (n / i).lcm (n / j) = n / (i.gcd j) := by
  have hg := dvd_trans (Nat.gcd_dvd_left i j) hi
  have hl := Nat.lcm_dvd (Nat.div_dvd_of_dvd hi) (Nat.div_dvd_of_dvd hj)
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd ((complement_order hn hi hg).mpr (Nat.gcd_dvd_left _ _))
      ((complement_order hn hj hg).mpr (Nat.gcd_dvd_right _ _))
  · have q := (complement_order hn hg (Nat.div_dvd_of_dvd hl)).mpr
    rw [Nat.div_div_self hl hn.ne'] at q
    apply q
    exact Nat.dvd_gcd
      ((complement_order hn hi (Nat.div_dvd_of_dvd hl)).mp
        (by rw [Nat.div_div_self hl hn.ne']; exact Nat.dvd_lcm_left _ _))
      ((complement_order hn hj (Nat.div_dvd_of_dvd hl)).mp
        (by rw [Nat.div_div_self hl hn.ne']; exact Nat.dvd_lcm_right _ _))

/-- Projection onto functions visible in a reading with `d` possible outcomes. -/
def visible (T : Table X) (d : ℕ) : Matrix X X ℂ := average T (Fintype.card X / d)

theorem Optimal.visible_mul (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    visible T i * visible T j = visible T (i.gcd j) := by
  unfold visible
  rw [h.average_mul (Nat.div_dvd_of_dvd hi) (Nat.div_dvd_of_dvd hj),
    complement_meet Fintype.card_pos hi hj]

theorem Optimal.visible_full (h : Optimal T) [DecidableEq X] :
    visible T (Fintype.card X) = 1 := by
  rw [visible, Nat.div_self Fintype.card_pos, average, Nat.cast_one, inv_one, one_smul]
  ext x y
  rw [incidence, Matrix.of_apply, h.discrete, Setoid.bot_def, Matrix.one_apply]
  by_cases p : x = y <;> simp only [p, ↓reduceIte]

omit [Nonempty X] in
theorem incidence_trace (T : Table X) (i : ℕ) :
    (incidence T i).trace = (Fintype.card X : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, incidence, Matrix.of_apply, (T i).iseqv.refl,
    if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem visible_trace (T : Table X) (hi : i ∣ Fintype.card X) :
    (visible T i).trace = (i : ℂ) := by
  have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hi) Fintype.card_pos
  have ne : ((Fintype.card X / i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [visible, average, trace_smul, incidence_trace, smul_eq_mul]
  calc
    _ = ((Fintype.card X / i : ℕ) : ℂ)⁻¹ * (((Fintype.card X / i : ℕ) : ℂ) * i) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hi]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ne, one_mul]

#print axioms Optimal.incidence_mul
#print axioms Optimal.visible_mul
#print axioms Optimal.visible_full
#print axioms visible_trace

end GaloisForLFunctions.HTGeometry.UniformObservations
