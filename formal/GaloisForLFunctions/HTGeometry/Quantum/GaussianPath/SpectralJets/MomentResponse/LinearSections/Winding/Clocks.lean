import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.OrderedResponse.Physical
import GaloisForLFunctions.HTGeometry.SortedEnsembleSpectrumScaling
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.WindowEvent
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Schedule

/-! # Clocks defined by readings of the ordered spectrum

The coefficients may have both signs. The same formula covers
extreme levels, bulk gaps, and differences of band averages. -/

open MeasureTheory Filter Set Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open FiniteDates Dephasing.PairedFields OrderedResponse Repulsion UniformResponse
open SharpOccupation
variable {n : ℕ}

abbrev Reading (n : ℕ) := Rank n → ℝ
def clock (c : Reading n) (x : Coeff n) := ∑ i, c i*level x i
def drift (c : Reading n) (x y : Coeff n) := ∑ i, c i*shift x y i

theorem drift_bound (c : Reading n) (x y : Coeff n) :
    |drift c x y| ≤ mass c*mass y := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (shift_le x y i) (abs_nonneg _)

theorem clock_bound (c : Reading n) (x : Coeff n) : |clock c x| ≤ mass c * mass x := by
  simpa only [clock,drift,level_eq] using drift_bound c x x

theorem dimension (K : ℕ) (hk : 4096 ≤ K) : (K:ℝ)^2 ≤ 2^K := by
  exact_mod_cast (square_price K).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 16+2*(K/256) ≤ K))

/-- D times the error on one level still fits in the angular slack. -/
theorem drift_error (x y : Coeff n) (c : Reading n) (hk : 4096 ≤ n+2)
    (h : ∀ z, rise variation x z ≤ rate n*mass z^2)
    (hy : mass y ≤ ((n+2:ℕ):ℝ)^2) (hc : mass c ≤ 2^(n+2))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |clock c (x+ρ • y)-clock c x-ρ*drift c x y| ≤ ((2:ℝ)^(n+2))^9 * ρ^2 := by
  let K := n+2
  let D : ℝ := 2^K
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hK := dimension _ hk
  let e := OrderedResponse.error x (ρ • y)
  have ha : |clock c (x+ρ • y)-clock c x-ρ*drift c x y| ≤ mass c*(∑ i, |e i|) := by
    conv_lhs => simp only [clock,drift,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [mass,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show c i*level (x+ρ • y) i-c i*level x i-ρ*(c i*shift x y i) = -(c i*e i) by
      unfold e OrderedResponse.error; rw [shift_smul]; ring,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (e j)) (Finset.mem_univ i)) (abs_nonneg _)
  have hn : 0 ≤ ∑ i, |e i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs := (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 2)).trans
    (total_cost x h (ρ • y))
  have hm : mass (ρ • y) ≤ ρ * D := by
    simpa only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hρ,Finset.mul_sum]
      using mul_le_mul_of_nonneg_left (hy.trans hK) hρ
  have hu : (K:ℝ) ≤ D := by unfold D; exact_mod_cast Nat.lt_two_pow_self.le
  have hr : rate n ≤ D^5 := by
    rw [show 5=2+3 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) (sq_nonneg _)
  have hsq : 0 ≤ mass (ρ • y) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv := hs.trans (mul_le_mul hr (pow_le_pow_left₀ hsq hm 2) (sq_nonneg _) (by positivity))
  apply (ha.trans (mul_le_mul hc hv hn (by positivity))).trans
  rw [show D*(D^5*(ρ*D)^2) = D^8*ρ^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) (sq_nonneg _)

theorem generator_scale (x : Coeff n) (a : ℝ) :
    (generator (a • x)).val = (a:ℂ) • (generator x).val := by
  simp only [generator,pathHamiltonian_eq_sum,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Finset.smul_sum,smul_smul]

private def numbered (x : Coeff n) :=
  let e := Fintype.equivFin (Index n)
  Matrix.reindex e e (generator x).val

private theorem numbered_hermitian (x : Coeff n) : (numbered x).IsHermitian :=
  (generator x).2.isHermitian.reindex _

private theorem sorted_numbered (x : Coeff n) :
    sortedTuple (numbered_hermitian x).eigenvalues = level x :=
  sortedTuple_eigenvalues_reindex (Fintype.equivFin (Index n)) (generator x).2.isHermitian

private theorem level_smul (x : Coeff n) {a : ℝ} (ha : 0 < a) :
    level (a • x) = fun i => a*level x i := by
  have he : numbered (a • x) = (a:ℂ) • numbered x := by
    ext i j
    simp only [numbered,Matrix.reindex_apply,generator_scale,Matrix.smul_apply]
  have hs {A : Matrix (Rank n) (Rank n) ℂ} (hA : A.IsHermitian)
      (h : A = (a:ℂ) • numbered x) :
      sortedTuple hA.eigenvalues = fun i => a * level x i := by
    subst A
    rw [sortedTuple_eigenvalues_real_smul (numbered_hermitian x) ha hA,sorted_numbered]
  exact (sorted_numbered (a • x)).symm.trans (hs _ he)

theorem clock_smul (c : Reading n) (x : Coeff n) {a : ℝ} (ha : 0 < a) :
    clock c (a • x) = a*clock c x := by
  rw [clock,clock,level_smul x ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem continuous_clock (c : Reading n) : Continuous (clock c) := by
  have hc : Continuous (fun x : Coeff n => (generator x).val) := by
    simp only [generator,pathHamiltonian_eq_sum]
    fun_prop
  let e := Fintype.equivFin (Index n)
  have hg : Continuous (numbered (n:=n)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hc)
  have hL : Continuous (level (n:=n)) := by
    rw [show level (n:=n) = fun x => sortedTuple (numbered_hermitian x).eigenvalues from
      funext fun x => (sorted_numbered x).symm]
    exact continuous_sortedTuple_eigenvalues hg _
  unfold clock
  fun_prop

#print axioms drift_error
#print axioms continuous_clock
#print axioms clock_smul

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
