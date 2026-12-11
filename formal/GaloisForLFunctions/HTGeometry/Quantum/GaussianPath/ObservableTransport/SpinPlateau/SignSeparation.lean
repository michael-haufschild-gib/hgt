import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.WeightedCut
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.RiemannGaussian.HermitianRankTrace.VonNeumann

/-! # A cut gives exponentially many separated sign conjugates of one observable -/
open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
noncomputable section
variable {I : Type}
local notation "Mat" => Matrix I I ℂ

/-- Conjugation by the diagonal sign matrix leaves the diagonal fixed. -/
def signConjugate (A : Mat) (x : I→Bool) : Mat :=
  of fun i j => if x i=x j then A i j else -A i j

private theorem cross_entry (A : Mat) (x y : I→Bool) {i j : I}
    (hi : x i≠y i) (hj : x j=y j) :
    ‖(signConjugate A x-signConjugate A y) j i‖=2*‖A j i‖ := by
  change ‖(if x j=x i then A j i else -A j i)-(if y j=y i then A j i else -A j i)‖=_
  rw [←hj]
  cases hx : x i <;> cases hy : y i <;> cases h : x j <;>
    simp_all [sub_eq_add_neg,←two_mul]

variable [Fintype I] [DecidableEq I]

/-- The complement fixes every remaining sign in a common operator ball:
a changed sign reverses a whole complementary column of norm greater than e. -/
theorem sign_eq_of_close [Nonempty I] (A : Mat) (c : I→Bool) (side : Bool) (e : ℝ) (x y : I→Bool)
    (hc : ∀ i, e^2<∑ j, if c i=c j then 0 else ‖A j i‖^2)
    (hout : ∀ j, c j≠side → x j=y j) (hd : ‖signConjugate A x-signConjugate A y‖≤2*e) :
    x=y := by
  funext i
  by_contra h
  have hi : c i=side := by_contra fun hn => h (hout i hn)
  let M := signConjugate A x-signConjugate A y
  have hmass : 4*(∑ j, if c i=c j then 0 else ‖A j i‖^2)≤∑ j, ‖M j i‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    split_ifs with hj
    · simpa only [mul_zero] using sq_nonneg ‖M j i‖
    · have hse := cross_entry A x y h (hout j (fun he => hj (hi.trans he.symm)))
      change 4*‖A j i‖^2≤‖(signConjugate A x-signConjugate A y) j i‖^2
      rw [hse]
      linarith only
  have hcol := sum_normSq_column_le_opNorm_sq M i
  have hupper := pow_le_pow_left₀ (norm_nonneg M) hd 2
  linarith only [hmass,hcol,hupper,hc i]

/-- Each column of a Hermitian unitary with small diagonal has large
mass on the opposite side of a single common spectral cut. -/
theorem observable_cut (A : Mat) (hA : A.IsHermitian) (hu : A∈unitary Mat) (δ e : ℝ)
    (hdiag : ∀ i, ‖A i i‖≤δ) (hgap : 2*e^2<1-δ^2) :
    ∃ c : I→Bool, ∀ i, e^2<∑ j, if c i=c j then 0 else ‖A j i‖^2 := by
  obtain ⟨c,hc⟩ := exists_local_half_cut (fun i j => ‖A j i‖^2) (by
    intro i j
    have hh := congrFun (congrFun hA.eq i) j
    change (starRingEnd ℂ) (A j i)=A i j at hh
    rw [←hh,RCLike.norm_conj])
  refine ⟨c,fun i => ?_⟩
  have hcol : (∑ j, ‖A j i‖^2)=1 := (mem_doublyStochastic_iff_sum.mp
    (RiemannGaussian.HermitianRankTrace.normSqMatrix_mem_doublyStochastic_of_unitary hu)).2.2 i
  have h := hc i
  rw [hcol] at h
  have hδ := pow_le_pow_left₀ (norm_nonneg _) (hdiag i) 2
  linarith only [h,hgap,hδ]

#print axioms sign_eq_of_close
#print axioms observable_cut
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
