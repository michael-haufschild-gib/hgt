import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Derivative
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Calibration
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Grid
import GaloisForLFunctions.HTGeometry.HermitianSubmoduleTraceOrthonormal

/-! # Interpolation of Gibbs averages

Normalize the entire determinant by the fixed partition sums
at the calibration. At real arguments the correction back to
the actual Gibbs probabilities is a product of row factors. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
private abbrev Op (ι : Type) := Matrix ι ι ℂ
variable {q : ℕ} {B : ℝ}

def denominator (A : Op ι) (β : ℝ) := (trace (exp (β • A))).re

def inserted (A Z : Op ι) (β : ℝ) := (trace (exp (β • A)*Z)).re

def averages (A : Op ι) (Z : Fin q → Op ι) (B : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => inserted A (Z j) (temperature B i)/denominator A (temperature B i)

def extended (A E : Op ι) (Z : Fin q → Op ι) (B : ℝ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    let β := temperature B i
    trace (exp (β • A+z • (β • E))*Z j)/(denominator A β:ℂ)

theorem denominator_eq {A : Op ι} (h : A.IsHermitian) (β : ℝ) :
    denominator A β = ∑ i, Real.exp (β*h.eigenvalues i) := by
  rw [denominator,trace_partition h,Complex.ofReal_re]

theorem denominator_pos {A : Op ι} (h : A.IsHermitian) (β : ℝ) : 0<denominator A β := by
  rw [denominator_eq h]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem entire (A E : Op ι) (Z : Fin q → Op ι) (B : ℝ) :
    Differentiable ℂ fun z => (extended A E Z B z).det := by
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply differentiable_const.mul
  apply Differentiable.fun_finsetProd
  intro j _
  exact (show Differentiable ℂ (fun z => trace
    (exp (temperature B (σ j) • A+z • (temperature B (σ j) • E))*Z j)) from
      fun z => (analytic_insertion _ _ _ z).differentiableAt).div_const _

theorem extended_real {A E : Op ι} {Z : Fin q → Op ι} (hA : A.IsHermitian)
    (hZ : ∀ j, (Z j).IsHermitian) (t : ℝ) (hH : (A+t • E).IsHermitian) (B : ℝ) :
    ((extended A E Z B t).det).re =
      (∏ i, denominator (A+t • E) (temperature B i)/denominator A (temperature B i)) *
        (averages (A+t • E) Z B).det := by
  let H := A+t • E
  let v (i : Fin q) := denominator H (temperature B i)/denominator A (temperature B i)
  let M := Matrix.of fun i j => v i*averages H Z B i j
  have he : extended A E Z B t=Complex.ofRealHom.mapMatrix M := by
    ext i j
    let β := temperature B i
    have hd : (β • H).IsHermitian := hH.smul (show IsSelfAdjoint β from star_trivial β)
    have hc : β • A+(t:ℂ) • (β • E)=β • H := by
      rw [Complex.coe_smul,smul_comm t β,←smul_add]
    rw [extended,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    change trace (exp (β • A+(t:ℂ) • (β • E))*Z j)/(denominator A β:ℂ)=
      (((denominator H β/denominator A β)*(inserted H (Z j) β/denominator H β):ℝ):ℂ)
    rw [hc,trace_mul_eq_ofReal_re hd.exp (hZ j),←Complex.ofReal_div]
    change ((inserted H (Z j) β/denominator A β:ℝ):ℂ)=_
    apply congrArg Complex.ofReal
    have h₁ : 0<denominator H β := denominator_pos hH _
    have h₂ := denominator_pos hA β
    field_simp
  rw [he,←RingHom.map_det,show Complex.ofRealHom M.det=(M.det:ℂ) from rfl,Complex.ofReal_re]
  exact Matrix.det_mul_column v (averages H Z B)

private theorem norm_det (A : Matrix (Fin q) (Fin q) ℂ) {L : ℝ} (h : ∀ i j, ‖A i j‖≤L) :
    ‖A.det‖≤q.factorial*L^q := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hb (σ : Equiv.Perm (Fin q)) :
      ‖((Equiv.Perm.sign σ:ℤ):ℂ)*∏ i, A (σ i) i‖ ≤ L^q := by
    have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;> simp [h']
    rw [norm_mul,hs,one_mul,norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  refine (sum_le_sum fun σ _ => hb σ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

def entryPrice (q : ℕ) := (2:ℝ)^(2*q^22)

theorem factorial_bound (q : ℕ) : (q.factorial:ℝ)≤2^(q*q) := by
  rw [pow_mul]
  exact_mod_cast ((Nat.factorial_le_pow q).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le q))

theorem product_price (hq : 1024≤q) : q.factorial*(entryPrice q)^q ≤ 2^(q^24) := by
  apply (mul_le_mul_of_nonneg_right (factorial_bound q)
    (by unfold entryPrice;positivity : 0≤(entryPrice q)^q)).trans
  rw [entryPrice,←pow_mul,←pow_add]
  have h₁ : q*q≤q^23 := (sq q).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : 3*q^23≤q^24 :=
    (Nat.mul_le_mul_right _ (by omega : 3≤q)).trans_eq (pow_succ' q 23).symm
  exact pow_le_pow_right₀ (by norm_num) (by rw [mul_assoc,←pow_succ];omega)

theorem perturbation_price {E : Op ι} (hq : 1024≤q) (hE : ‖E‖≤2*(q:ℝ)^19)
    {β : ℝ} (hβ : 0≤β) (hβ' : β≤(q:ℝ)^2) {z : ℂ} (hz : ‖z‖≤3) :
    Real.exp (‖z • (β • E)‖+2)≤entryPrice q := by
  apply exp_bound
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hβ,Nat.cast_pow]
  have hl : 1024 ≤ (q:ℝ) := by exact_mod_cast hq
  have hh : 1≤(q:ℝ)^21 := one_le_pow₀ (by linarith only [hl])
  have h := mul_le_mul hz (mul_le_mul hβ' hE (norm_nonneg _) (sq_nonneg _))
    (mul_nonneg hβ (norm_nonneg _)) (by norm_num)
  linarith only [h,hh,mul_le_mul_of_nonneg_left hl (show 0≤(q:ℝ)^21 by positivity)]

theorem extended_bound {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024≤q)
    (hA : A.IsHermitian) (hE : ‖E‖≤2*(q:ℝ)^19) (hZ : ∀ j, ‖Z j‖≤2)
    (hB : 1≤B) (hb : B≤q) {z : ℂ} (hz : ‖z‖≤3) :
    ‖(extended A E Z B z).det‖≤2^(q^24) := by
  refine (norm_det _ ?_).trans (product_price hq)
  intro i j
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hv : 0<denominator A β := denominator_pos hA _
  change ‖trace (exp (β • A+z • (β • E))*Z j)/(denominator A β:ℂ)‖≤_
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,div_le_iff₀ hv]
  refine (insertion_bound hA β _ (Z j)).trans ?_
  rw [←denominator_eq hA]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (add_le_add le_rfl (hZ j))).trans
      (perturbation_price hq hE (zero_le_one.trans (hB.trans h.1)) h.2 hz)) hv.le

theorem ratio {A E : Op ι} (hq : 1024≤q) (hA : A.IsHermitian)
    (hE : ‖E‖≤2*(q:ℝ)^19) (hB : 1≤B) (hb : B≤q)
    {t : ℝ} (ht : |t|≤3) (i : Fin q) :
    denominator (A+t • E) (temperature B i)/denominator A (temperature B i) ≤ entryPrice q := by
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hv := denominator_pos hA β
  have ht' : ‖(t:ℂ)‖≤3 := by rw [Complex.norm_real,Real.norm_eq_abs];exact ht
  rw [div_le_iff₀ hv]
  unfold denominator
  rw [smul_add,smul_comm β t,←Complex.coe_smul t]
  apply (Complex.re_le_norm _).trans
  apply (norm_trace_exp hA β _).trans
  rw [←denominator_eq hA]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2))).trans
      (perturbation_price hq hE (zero_le_one.trans (hB.trans h.1)) h.2 ht')) hv.le

theorem witness_price (hq : 1024≤q) : tiny (q^8)≤Real.exp (-(2*(q:ℝ)^7))/2 := by
  have he : 2*(q:ℝ)^7 ≤ ((2*q^7:ℕ):ℝ) := by push_cast;exact le_rfl
  have h := exp_bound he
  rw [Real.exp_neg,←one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_right h two_pos.le).trans
    (by rw [←pow_succ];apply pow_le_pow_right₀ (by norm_num);rw [pow_succ']
        have h₁ := Nat.mul_le_mul_right (q^7) hq
        have h₂ : 0<q^7 := pow_pos (by omega) _
        omega))

theorem tested {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024≤q)
    (hA : A.IsHermitian) (hE : ‖E‖≤2*(q:ℝ)^19)
    (hZ : ∀ j, (Z j).IsHermitian) (hn : ∀ j, ‖Z j‖≤2)
    (hB : 1≤B) (hb : B≤q) (h : Calibrated B (averages A Z B)) :
    Tested q (fun z => (extended A E Z B z).det) := by
  refine ⟨entire ..,?_,fun _ hz => extended_bound hq hA hE hn hB hb hz⟩
  have h₀ := extended_real (E:=E) hA hZ 0 (by simpa using hA) B
  simp only [Complex.ofReal_zero,zero_smul,add_zero,div_self (denominator_pos hA _).ne',
    prod_const_one,one_mul] at h₀
  rw [h₀]
  exact (witness_price hq).trans ((calibrated_lower (by omega) hB hb h).trans (le_abs_self _))

theorem corrected {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024≤q)
    (hA : A.IsHermitian) (hE : ‖E‖≤2*(q:ℝ)^19) (hZ : ∀ j, (Z j).IsHermitian)
    (hB : 1≤B) (hb : B≤q) {t : ℝ} (ht : |t|≤3) (hH : (A+t • E).IsHermitian)
    (h : |(averages (A+t • E) Z B).det|≤tiny (q^29)) :
    |((extended A E Z B t).det).re|≤tiny (q^28) := by
  let v (i : Fin q) := denominator (A+t • E) (temperature B i)/denominator A (temperature B i)
  have hp (i : Fin q) : 0≤v i :=
    (div_pos (denominator_pos hH _) (denominator_pos hA _)).le
  have hv : (∏ i, v i)≤(2:ℝ)^(q^24) := by
    apply (prod_le_prod (fun i _ => hp i) (fun i _ => ratio hq hA hE hB hb ht i)).trans
    rw [prod_const,card_univ,Fintype.card_fin]
    have hf : (1:ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
    exact (le_mul_of_one_le_left (by unfold entryPrice;positivity) hf).trans (product_price hq)
  rw [extended_real hA hZ t hH,abs_mul,abs_of_nonneg (prod_nonneg fun i _ => hp i)]
  refine (mul_le_mul hv h (abs_nonneg _) (by positivity)).trans (tiny_ratio ?_)
  have hp' := Nat.pow_le_pow_right (by omega : 0<q) (by norm_num : 24≤28)
  have h₂ := Nat.mul_le_mul_left (q^28) hq
  rw [pow_succ]
  omega

#print axioms tested
#print axioms corrected

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
