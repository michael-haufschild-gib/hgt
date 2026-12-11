import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Contraction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.RowFrame

/-! # Orthogonal changes of paired Clifford generators -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

def ac (a b : Op I) := a * b + b * a

/-- Orthogonal Clifford generators of common square D. -/
def family (p : Fin K → Op I) (D : Op I) : Prop :=
  ∀ i j, ac (p i) (p j) = if i = j then (2:ℝ) • D else 0

def cross (p q : Fin K → Op I) : Prop := ∀ i j, ac (p i) (q j) = 0

omit [DecidableEq I] in
theorem family_of_sq {p : Fin K → Op I} {D : Op I} (hs : ∀ i, p i * p i = D)
    (ha : ∀ i j, i ≠ j → p i * p j = -(p j * p i)) : family p D := by
  intro i j
  by_cases h : i=j
  · subst j
    rw [ac,hs,two_smul,if_pos rfl]
  · rw [ac,ha i j h,neg_add_cancel,if_neg h]

omit [DecidableEq I] in
theorem family.sq {p : Fin K → Op I} {D : Op I} (h : family p D) (i : Fin K) :
    p i * p i = D := by
  apply smul_right_injective (Op I) (two_ne_zero : (2:ℝ) ≠ 0)
  simpa only [ac,if_true,two_smul] using h i i

omit [DecidableEq I] in
theorem family.anti {p : Fin K → Op I} {D : Op I} (h : family p D) {i j : Fin K}
    (hne : i ≠ j) : p i * p j = -(p j * p i) :=
  add_eq_zero_iff_eq_neg.mp ((h i j).trans (if_neg hne))

omit [DecidableEq I] in
theorem cross.anti {p q : Fin K → Op I} (h : cross p q) (i j : Fin K) :
    p i * q j = -(q j * p i) := add_eq_zero_iff_eq_neg.mp (h i j)

omit [DecidableEq I] in
theorem cross.symm {p q : Fin K → Op I} (h : cross p q) : cross q p := by
  intro i j
  rw [ac,add_comm]
  exact h j i

/-- The columns of U are the new generators in the old coordinates. -/
def rotate (U : Square K) (p : Fin K → Op I) (k : Fin K) : Op I :=
  ∑ i, U i k • p i

omit [DecidableEq I] in
theorem ac_rotate_left (U : Square K) (p : Fin K → Op I) (i : Fin K) (b : Op I) :
    ac (rotate U p i) b = ∑ k, U k i • ac (p k) b := by
  simp only [ac,rotate,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem ac_rotate_right (U : Square K) (p : Fin K → Op I) (i : Fin K) (b : Op I) :
    ac b (rotate U p i) = ∑ k, U k i • ac b (p k) := by
  simp only [ac,rotate,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem family.rotate {p : Fin K → Op I} {D : Op I} (hp : family p D)
    {U : Square K} (hU : U * Uᵀ = 1) : family (rotate U p) D := by
  intro i j
  have h : ∑ k, U k i * U k j = if i = j then 1 else 0 := by
    have he := congrArg (fun M : Square K => M i j) (mul_eq_one_comm.mp hU)
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using he
  rw [ac_rotate_left]
  unfold family at hp
  simp only [ac_rotate_right,hp,smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true]
  have he (k) : U k i • U k j • (2:ℝ) • D = (U k i * U k j) • (2:ℝ) • D := (mul_smul _ _ _).symm
  simp_rw [he]
  rw [←sum_smul,h]
  split <;> simp

omit [DecidableEq I] in
theorem cross.rotate {p q : Fin K → Op I} (h : cross p q) (U V : Square K) :
    cross (rotate U p) (rotate V q) := by
  intro i j
  rw [ac_rotate_left]
  unfold cross at h
  simp only [ac_rotate_right,h,smul_zero,sum_const_zero]

omit [Fintype I] [DecidableEq I] in
theorem unrotate {U : Square K} (hU : U * Uᵀ = 1) (p : Fin K → Op I) (i : Fin K) :
    ∑ k, U i k • rotate U p k = p i := by
  simp only [rotate,smul_sum,smul_smul]
  rw [sum_comm]
  have h (j) : ∑ k, U i k * U j k = if i = j then 1 else 0 := by
    have he := congrArg (fun M : Square K => M i j) hU
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using he
  simp_rw [←sum_smul,h]
  simp [ite_smul]

#print axioms family.rotate
#print axioms unrotate
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
