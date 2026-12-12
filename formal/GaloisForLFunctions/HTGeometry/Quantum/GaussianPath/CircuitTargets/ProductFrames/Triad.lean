import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Rotations

/-! # Recovering one spin rotation from three local vectors

At an interior site use the onsite field and the two neighbouring
fields transported across their bonds. Changes of coordinates at the
neighbours cancel. Only the central rotation acts on this triad. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section

abbrev Vector3 := Fin 3 → ℝ

def columns {R : Type*} (x y z : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => ![x i,y i,z i] j

def triad {R : Type*} [CommRing R]
    (x : Fin 3 → R) (A : Matrix (Fin 3) (Fin 3) R) (y : Fin 3 → R)
    (B : Matrix (Fin 3) (Fin 3) R) (z : Fin 3 → R) :=
  columns x (A *ᵥ y) (B *ᵥ z)

private theorem transform (U V : Frame) (A : Axes) (x : Vector3) :
    (rotation U * A * (rotation V)ᵀ) *ᵥ (rotation V *ᵥ x) =
      rotation U *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec,Matrix.mul_assoc,orthogonal,Matrix.mul_one,mulVec_mulVec]

theorem triad_covariant (U V W : Frame) (x : Vector3) (A : Axes)
    (y : Vector3) (B : Axes) (z : Vector3) :
    triad (rotation U *ᵥ x) (rotation U*A*(rotation V)ᵀ) (rotation V *ᵥ y)
      (rotation U*B*(rotation W)ᵀ) (rotation W *ᵥ z) = rotation U * triad x A y B z := by
  rw [triad,transform,transform]
  ext i j
  fin_cases j <;> simp [columns,triad,Matrix.mul_apply,mulVec,dotProduct]

variable {b d : ℝ}

private theorem row_three {f : Fin 3 → ℝ} {r : ℝ} (h : ∀ i, |f i| ≤ r) :
    |∑ i, f i| ≤ 3*r := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=univ) fun i _ => h i

theorem mv_bound {A : Axes} {x : Vector3} {u v : ℝ}
    (ha : ∀ i j, |A i j| ≤ u) (hx : ∀ i, |x i| ≤ v) (i : Fin 3) :
    |(A *ᵥ x) i| ≤ 3*(u*v) := by
  apply row_three (f:=fun j => A i j*x j)
  intro j
  rw [abs_mul]
  exact mul_le_mul (ha i j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (ha i j))

theorem triad_bound (hb : 1 ≤ b) {x y z : Vector3} {A B : Axes}
    (hx : ∀ i, |x i| ≤ b) (ha : ∀ i j, |A i j| ≤ b) (hy : ∀ i, |y i| ≤ b)
    (hB : ∀ i j, |B i j| ≤ b) (hz : ∀ i, |z i| ≤ b) (i j : Fin 3) :
    |triad x A y B z i j| ≤ 3*(b*b) := by
  fin_cases j
  · exact (hx i).trans (by nlinarith only [hb])
  · exact mv_bound ha hy i
  · exact mv_bound hB hz i

private theorem mv_change {A C : Axes} {x y : Vector3}
    (ha : ∀ i j, |A i j| ≤ b) (hy : ∀ i, |y i| ≤ 3*b)
    (hm : ∀ i j, |A i j-C i j| ≤ d) (hv : ∀ i, |x i-y i| ≤ d) (i : Fin 3) :
    |(A *ᵥ x) i - (C *ᵥ y) i| ≤ 12*b*d := by
  have he : A *ᵥ x-C *ᵥ y=A *ᵥ (x-y)+(A-C) *ᵥ y := by
    rw [mulVec_sub,sub_mulVec]
    abel
  rw [←Pi.sub_apply,he,Pi.add_apply]
  apply (abs_add_le _ _).trans
  exact (add_le_add (mv_bound ha (x:=x-y) hv i) (mv_bound (A:=A-C) hm hy i)).trans_eq (by ring)

theorem triad_change (hb : 1 ≤ b) (hd : 0 ≤ d) {x y z x' y' z' : Vector3} {A B A' B' : Axes}
    (ha : ∀ i j, |A i j| ≤ b) (hy : ∀ i, |y' i| ≤ 3*b)
    (hB : ∀ i j, |B i j| ≤ b) (hz : ∀ i, |z' i| ≤ 3*b)
    (hx : ∀ i, |x i-x' i| ≤ d) (hm : ∀ i j, |A i j-A' i j| ≤ d)
    (hr : ∀ i, |y i-y' i| ≤ d) (hn : ∀ i j, |B i j-B' i j| ≤ d)
    (hl : ∀ i, |z i-z' i| ≤ d) (i j : Fin 3) :
    |(triad x A y B z - triad x' A' y' B' z') i j| ≤ 12*b*d := by
  fin_cases j
  · exact (hx i).trans (le_mul_of_one_le_left hd (by linarith only [hb]))
  · exact mv_change ha hy hm hr i
  · exact mv_change hB hz hn hl i

private theorem adjugate_bound {A : Axes} {r : ℝ} (h : ∀ i j, |A i j| ≤ r) (i j : Fin 3) :
    |A.adjugate i j| ≤ 2*(r*r) := by
  have hp (a b c e) : |A a b * A c e| ≤ r*r := by
    rw [abs_mul]
    exact mul_le_mul (h a b) (h c e) (abs_nonneg _) ((abs_nonneg _).trans (h a b))
  rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    det_fin_two,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hp ..) (hp ..))

/-- A uniform determinant threshold suffices. No control of a singular
direction is needed at a site below threshold. -/
theorem spin_control {A : Axes} {U : Frame} {r : ℝ} (hr : 0 < r) (hd : r ≤ |A.det|)
    (hb : 1 ≤ b) (hA : ∀ i j, |A i j| ≤ 3*(b*b))
    (hc : ∀ i j, |(A-rotation U*A) i j| ≤ 12*b*d) :
    ‖U.val-center U • (1:Spin)‖ ≤ 3240*b^5*d/r := by
  have he : (rotation U*A-A)*A.adjugate = A.det • (rotation U-1) := by
    rw [sub_mul,Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one,smul_sub]
  have h (i j : Fin 3) : |(rotation U-1) i j| ≤ 648*b^5*d/r := by
    apply (le_div_iff₀ hr).mpr
    apply (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
    rw [mul_comm,←abs_mul,←smul_eq_mul,←Matrix.smul_apply,←he,Matrix.mul_apply]
    have h₀ : 0 ≤ b := zero_le_one.trans hb
    refine le_trans (row_three (r:=(12*b*d)*(2*(3*(b*b)*(3*(b*b))))) (fun k => ?_)) (le_of_eq (by ring))
    rw [abs_mul]
    have hh : |(rotation U * A-A) i k| ≤ 12*b*d := by
      rw [Matrix.sub_apply,abs_sub_comm]
      exact hc i k
    exact mul_le_mul hh (adjugate_bound hA k j) (abs_nonneg _) ((abs_nonneg _).trans hh)
  exact (center_bound h).trans_eq (by ring)

#print axioms triad_covariant
#print axioms spin_control

end
end GaloisForLFunctions.HTGeometry.ProductFrames
