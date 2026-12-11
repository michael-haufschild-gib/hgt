import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.SignSeparation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.EndpointForms

/-! # A common spectral cut for any anticommuting pair of readouts -/
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.PairedReadouts
open SpinPlateau
open private diagonal_real from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.EndpointForms
open private cross_entry from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.SignSeparation
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ

/-- Two anticommuting Hermitian unitaries have diagonal readings in the
unit disk. The real linear combination with these readings as coefficients
has squared norm equal to the sum of their squares. -/
theorem diagonal_disk (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hu : A∈unitary Mat) (hv : B∈unitary Mat) (hanti : A*B= -(B*A)) (i : I) :
    ‖A i i‖^2 + ‖B i i‖^2 ≤ 1 := by
  let a := (A i i).re
  let b := (B i i).re
  let q := a^2+b^2
  let Y : Mat := (a:ℂ) • A + (b:ℂ) • B
  have hq : 0≤q := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hAA : A*A=1 := by simpa only [Matrix.star_eq_conjTranspose,hA.eq] using (Unitary.mem_iff.mp hu).1
  have hBB : B*B=1 := by simpa only [Matrix.star_eq_conjTranspose,hB.eq] using (Unitary.mem_iff.mp hv).1
  have hY : star Y = Y := by
    simp only [Y,star_add,star_smul,Complex.star_ofReal,Matrix.star_eq_conjTranspose,hA.eq,hB.eq]
  have hsq : star Y*Y=(q:ℂ) • (1:Mat) := by
    rw [hY]
    simp only [Y,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hAA,hBB,hanti,smul_neg]
    rw [mul_comm (b:ℂ) (a:ℂ)]
    push_cast [q]
    simp only [pow_two,add_smul]
    abel
  have hn := CStarRing.norm_star_mul_self (x:=Y)
  rw [hsq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,norm_one,mul_one] at hn
  have ha : A i i=(a:ℂ) := diagonal_real _ hA _
  have hb : B i i=(b:ℂ) := diagonal_real _ hB _
  have hy : Y i i=(q:ℂ) := by
    simp only [Y,add_apply,smul_apply,smul_eq_mul,ha,hb,q,Complex.ofReal_add,Complex.ofReal_pow,pow_two]
  have hentry := norm_entry_le_l2_opNorm Y i i
  rw [hy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq] at hentry
  have hd : q≤1 := by nlinarith only [pow_le_pow_left₀ hq hentry 2,hn]
  rw [ha,hb,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact hd

/-- The same cut works for both readouts. At every column at least one
readout carries a quarter of its squared norm across the cut. -/
theorem pair_cut (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hu : A∈unitary Mat) (hv : B∈unitary Mat) (hanti : A*B= -(B*A)) :
    ∃ c : I→Bool, ∀ i, 1/4≤∑ j, if c i=c j then 0 else ‖A j i‖^2 ∨
                     1/4≤∑ j, if c i=c j then 0 else ‖B j i‖^2 := by
  have sym (M : Mat) (hM : M.IsHermitian) (i j : I) : ‖M j i‖=‖M i j‖ := by
    rw [←hM.apply i j,RCLike.norm_conj]
  obtain ⟨c,hc⟩ := exists_local_half_cut (fun i j => ‖A j i‖^2+‖B j i‖^2)
    (fun i j => by rw [sym A hA i j,sym B hB i j])
  refine ⟨c,fun i => ?_⟩
  have col (M : Mat) (hm : M∈unitary Mat) : (∑ j, ‖M j i‖^2)=1 :=
    (mem_doublyStochastic_iff_sum.mp
      (RiemannGaussian.HermitianRankTrace.normSqMatrix_mem_doublyStochastic_of_unitary hm)).2.2 i
  have h := hc i
  simp only [Finset.sum_add_distrib,col A hu,col B hv] at h
  have split (j : I) : (if c i=c j then 0 else ‖A j i‖^2+‖B j i‖^2)=
      (if c i=c j then 0 else ‖A j i‖^2)+(if c i=c j then 0 else ‖B j i‖^2) := by
    split <;> simp_all only [add_zero]
  simp only [split,Finset.sum_add_distrib] at h
  by_contra! hn
  linarith only [h,hn.1,hn.2,diagonal_disk A B hA hB hu hv hanti i]

/-- A single column with enough cut mass determines its sign when
all complementary signs have been fixed. -/
theorem recover_column (A : Mat) (c : I→Bool) (side : Bool) (r : ℝ) (x y : I→Bool)
    (i : I) (hi : c i=side) (hc : r^2<∑ j, if c i=c j then 0 else ‖A j i‖^2)
    (hout : ∀ j, c j≠side → x j=y j) (hd : ‖signConjugate A x-signConjugate A y‖≤2*r) :
    x i=y i := by
  by_contra h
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
  linarith only [hmass,hcol,hupper,hc]

#print axioms recover_column
#print axioms diagonal_disk
#print axioms pair_cut
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.PairedReadouts
