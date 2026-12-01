import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm

/-! # Averaging simultaneous input and output tests at a single circuit use -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev Test (I : Type*) [Fintype I] [DecidableEq I] := unitary (Mat I) × unitary (Mat I)

/-- Include each matched pair independently with probability p. -/
def sandwichMean (p : ℝ) (L : List (Test I)) (X : Mat I) : Mat I :=
  match L with
  | [] => X
  | a::l =>
    let Y := sandwichMean p l X
    ((1-p:ℝ):ℂ) • Y+(p:ℂ) • (a.1.val*Y*a.2.val)

private theorem sandwich_sub (p : ℝ) (L : List (Test I)) (X Y : Mat I) :
    sandwichMean p L X-sandwichMean p L Y=sandwichMean p L (X-Y) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [sandwichMean,←ih,smul_sub,mul_sub,sub_mul]
    abel

theorem sandwich_contractive (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) (L : List (Test I)) (X : Mat I) :
    ‖sandwichMean p L X‖≤‖X‖ := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    let Y := sandwichMean p L X
    change ‖((1-p:ℝ):ℂ) • Y+(p:ℂ) • (a.1.val*Y*a.2.val)‖≤_
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp.2),
      Real.norm_of_nonneg hp.1,CStarRing.norm_mul_mem_unitary _ a.2.2,CStarRing.norm_mem_unitary_mul _ a.1.2]
    exact (by ring : (1-p)*‖Y‖+p*‖Y‖=‖Y‖).le.trans ih

/-- The same circuit is used once in each reading, independently of the
number of tests. Its adjoint and its forward use each pay one operator error. -/
theorem reading_stability (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) (L : List (Test I)) (U V : unitary (Mat I)) :
    ‖star U.val*sandwichMean p L U.val-star V.val*sandwichMean p L V.val‖≤2*‖U.val-V.val‖ := by
  let A := sandwichMean p L U.val
  let B := sandwichMean p L V.val
  have ha : ‖A‖≤1 := (sandwich_contractive p hp L U.val).trans_eq (CStarRing.norm_of_mem_unitary U.2)
  have hd : ‖A-B‖≤‖U.val-V.val‖ := by
    dsimp only [A,B]
    rw [sandwich_sub]
    exact sandwich_contractive p hp L _
  have h := norm_sub_le_norm_sub_add_norm_sub (star U.val*A) (star V.val*A) (star V.val*B)
  rw [←sub_mul,←mul_sub,←star_sub,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)] at h
  have hz := (norm_mul_le (star (U.val-V.val)) A).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  rw [norm_star] at hz
  change ‖star U.val*A-star V.val*B‖≤_
  linarith only [h,hd,hz]

#print axioms reading_stability
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
