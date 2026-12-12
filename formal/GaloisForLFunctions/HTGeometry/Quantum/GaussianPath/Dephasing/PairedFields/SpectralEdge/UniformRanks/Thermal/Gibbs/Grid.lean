import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Grid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GaloisForLFunctions.HTGeometry.HolomorphicRealTaylor
import GaloisForLFunctions.HTGeometry.SampledSmallInterpolation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Slicing
import GaloisForLFunctions.HTGeometry.CauchyBinet

/-! # Scale choices for interpolation

Use n temperatures where n³¹ ≤ K ≤ n³². On a fixed disk,
growth by 2^(n²⁴) can then be paid for by n²⁵ samples on a
polynomial mesh at a cost below 2^(n²⁸). -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open SpectralJets.MomentResponse.LinearSections
open SpectralJets.MomentResponse.LinearSections.Growth
variable {K q N : ℕ}

def block (K : ℕ) := Nat.find (show ∃ q : ℕ, K ≤ q^32 from
  ⟨K+1,(Nat.le_succ K).trans (Nat.le_self_pow (by norm_num) _)⟩)

theorem block_right (K : ℕ) : K ≤ (block K)^32 := Nat.find_spec _

theorem block_large (d : ℕ) :
    ∀ᶠ K in Filter.atTop, d ≤ block K := by
  filter_upwards [Filter.eventually_gt_atTop (d^32)] with K hK
  exact le_of_not_gt fun h => hK.not_ge ((block_right K).trans
    (Nat.pow_le_pow_left h.le _))

theorem block_left :
    ∀ᶠ K in Filter.atTop, (block K)^31 ≤ K := by
  filter_upwards [block_large (2^32)] with K hK
  let q := block K
  have hp : 2 ≤ q := le_trans (by norm_num) hK
  have hn : (q-1)^32 < K := by
    exact lt_of_not_ge (Nat.find_min (show ∃ q : ℕ, K ≤ q^32 from
      ⟨K+1,(Nat.le_succ K).trans (Nat.le_self_pow (by norm_num) _)⟩)
      (show q-1 < block K by change q-1 < q;omega))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^32)
  calc
    _ ≤ q*q^31 := Nat.mul_le_mul_right _ hK
    _ = q^32 := (pow_succ' q 31).symm
    _ ≤ (2*(q-1))^32 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^32*K := by rw [mul_pow];exact Nat.mul_le_mul_left _ hn.le

theorem exp_bound {x : ℝ} {a : ℕ} (h : x ≤ a) :
    Real.exp x ≤ 2^(2*a) := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [←mul_one (a:ℝ),Real.exp_nat_mul,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) a

def tiny (m : ℕ) := 1/(2:ℝ)^m

theorem tiny_pos (m : ℕ) : 0 < tiny m := by unfold tiny;positivity

theorem tiny_anti {a b : ℕ} (h : a ≤ b) : tiny b ≤ tiny a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem tiny_ratio {a b c : ℕ} (h : a+c ≤ b) :
    (2:ℝ)^c*tiny b ≤ tiny a := by
  rw [tiny,tiny,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,
    ←pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem tiny_gap {a b : ℕ} (h : a+2 ≤ b) : tiny b+tiny b < tiny a := by
  have he := tiny_ratio (a:=a) (b:=b) (c:=2) h
  linarith only [tiny_pos b,he]

def sep (K : ℕ) := 1/(2*(K:ℝ)^26)
def node (K i : ℕ) := (1+mesh K i)/2

theorem node_mem (hk : 1 ≤ K) {i : ℕ} (hi : i < K^5) : node K i ∈ Set.Icc (0:ℝ) (0+1) := by
  have h := mesh_bounds hk hi
  have hn : 1/(K:ℝ)^21 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hk))
  unfold node
  constructor <;> linarith only [h.1,h.2,hn]

theorem separated_nodes (hk : 1 ≤ K) {i j : ℕ} (h : i ≠ j) :
    sep K ≤ |node K i-node K j| := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  have he : node K i-node K j=((i:ℝ)-j)/(2*(K:ℝ)^26) := by
    unfold node mesh
    field_simp;ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*(K:ℝ)^26)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [abs_sub_comm]
    exact le_trans (by linarith only [show (i:ℝ)+1 ≤ j by exact_mod_cast h']) (le_abs_self _)
  exact le_trans (by linarith only [show (j:ℝ)+1 ≤ i by exact_mod_cast h']) (le_abs_self _)

theorem node_inj (hk : 1 ≤ K) : Function.Injective (node K) := by
  intro i j h
  by_contra hn
  have he := separated_nodes hk (i:=i) (j:=j) hn
  rw [h,sub_self,abs_zero] at he
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  exact (show 0 < sep K by unfold sep;positivity).not_ge he

theorem grid_loss (hk : 1 ≤ K) (ht : K ≤ q^32) (hq : 1024 ≤ q) (hn : N=q^25) :
    (N+1:ℝ)*(2^N/(sep K^N*N.factorial)) ≤ 2^(q^27) := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  have hs : 0 < sep K := by unfold sep;positivity
  have h₁ : 1 ≤ (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h₂ : (N+1:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N))
  have he : 2/sep K ≤ (2:ℝ)^(2+q*32*26) := by
    rw [sep,div_div_eq_mul_div,div_one,←mul_assoc,pow_add,pow_mul (2:ℝ) (q*32),pow_mul (2:ℝ) q]
    have ht' : (K:ℝ) ≤ ((2:ℝ)^q)^32 := by
      exact_mod_cast ht.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le _)
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ hp.le ht' _) (by positivity) (by norm_num)
  have hx : N+(2+q*32*26)*N ≤ q^27 := by
    rw [hn,show q^27=q^2*q^25 from pow_add q 2 25]
    rw [show q^25+(2+q*32*26)*q^25=(1+(2+q*32*26))*q^25 by ring]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left q hq;rw [sq];omega)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hx)
  rw [pow_add, pow_mul]
  refine mul_le_mul h₂ ?_ (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_right
    (by positivity : 0 ≤ sep K^N) h₁)).trans ?_
  rw [←div_pow]
  exact pow_le_pow_left₀ (by positivity) he _

/-- Both the interpolation term and the Cauchy remainder
fit below a quarter of the signal at the witness. -/
theorem grid_price (hk : 1 ≤ K) (ht : K ≤ q^32) (hq : 1024 ≤ q) (hn : N=q^25) :
    (N+1:ℝ)*(2^N/(sep K^N*N.factorial))*tiny (q^28) +
      (((N+1).factorial:ℝ)*2^(q^24)/2^(N+1))/(N+1).factorial < tiny (q^8) := by
  have h₀ : 0 < q := by omega
  have h₁ (m : ℕ) (hm : 9 ≤ m) : q^8+2+q^m ≤ q^(m+1) := by
    have hp := Nat.pow_le_pow_right h₀ (show 8 ≤ m by omega)
    have hl := (Nat.le_self_pow (show m ≠ 0 by omega) q)
    have ht' := Nat.mul_le_mul_left (q^m) hq
    rw [pow_succ]
    omega
  refine lt_of_le_of_lt (add_le_add ?_ ?_) (tiny_gap (a:=q^8) (b:=q^8+2) le_rfl)
  · exact (mul_le_mul_of_nonneg_right (grid_loss hk ht hq hn)
      (tiny_pos _).le).trans (tiny_ratio (h₁ 27 (by norm_num)))
  · have hp : 0 < ((N+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have he : (((N+1).factorial:ℝ)*2^(q^24)/2^(N+1))/(N+1).factorial =
        2^(q^24)*tiny (N+1) := by
      unfold tiny;field_simp
    rw [he]
    exact tiny_ratio ((h₁ 24 (by norm_num)).trans (by rw [hn];omega))

#print axioms grid_price

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## A quantitative Gibbs calibration

Use equally spaced temperatures in reverse order. The extra
constant column plays the role of a zero field. Each permutation
pays its squared displacement in the exponent. -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {q : ℕ} {B : ℝ}

def temperature (B : ℝ) (i : Fin q) := B*((q:ℝ)-i.val)
def strength (j : Fin q) := (q:ℝ)^3*j.val
def cost (B : ℝ) (i j : Fin q) := 2*temperature B i * strength j
def baseline (q : ℕ) (B : ℝ) := ∑ j : Fin q, cost B j j

theorem temperature_bounds (hB : 1 ≤ B) (hb : B ≤ q) (i : Fin q) :
    B ≤ temperature B i ∧ temperature B i ≤ (q:ℝ)^2 := by
  have hi : (i.val:ℝ)+1 ≤ q := by exact_mod_cast i.isLt
  have ht : 1 ≤ (q:ℝ)-i.val := by linarith only [hi]
  unfold temperature
  exact ⟨le_mul_of_one_le_right (zero_le_one.trans hB) ht,
    (mul_le_mul hb (sub_le_self _ (Nat.cast_nonneg _)) (zero_le_one.trans ht)
      (Nat.cast_nonneg _)).trans_eq (sq _).symm⟩

theorem strength_bounds (j : Fin q) : 0 ≤ strength j ∧ strength j ≤ (q:ℝ)^4 :=
  ⟨by unfold strength;positivity,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le)
      (by positivity : 0 ≤ (q:ℝ)^3)).trans_eq (pow_succ _ 3).symm⟩

theorem baseline_bound (hB : 1 ≤ B) (hb : B ≤ q) : baseline q B ≤ 2*(q:ℝ)^7 := by
  have h (j : Fin q) : cost B j j ≤ 2*(q:ℝ)^2*(q:ℝ)^4 := by
    have hi := temperature_bounds hB hb j
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi.2 two_pos.le) (strength_bounds j).2
      (strength_bounds j).1 (by positivity)
  refine (sum_le_sum (s:=univ) fun j _ => h j).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

private theorem displacement (σ : Equiv.Perm (Fin q)) (B : ℝ) :
    ∑ j, cost B (σ j) j = baseline q B +
      B*q^3 * ∑ j, (((σ j).val:ℝ)-j.val)^2 := by
  have h (j : Fin q) : cost B (σ j) j =
      cost B j j+B*q^3*(((σ j).val:ℝ)-j.val)^2 +
      B*q^3*((j.val:ℝ)^2-((σ j).val:ℝ)^2) := by
    unfold cost temperature strength
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
    Equiv.sum_comp σ (fun i => (i.val:ℝ)^2),sub_self,mul_zero,add_zero]
  rfl

theorem cost_gap (hB : 1 ≤ B) {σ : Equiv.Perm (Fin q)} (h : σ ≠ 1) :
    baseline q B+(q:ℝ)^3 ≤ ∑ j, cost B (σ j) j := by
  have hn : ∃ j, σ j ≠ j := by
    by_contra! h'
    exact h (Equiv.ext h')
  obtain ⟨j,hj⟩ := hn
  have hl : 1 ≤ (((σ j).val:ℝ)-j.val)^2 := by
    have hh : (σ j).val ≠ j.val := mt Fin.ext hj
    rcases lt_or_gt_of_ne hh with ht|ht
    · have hu : ((σ j).val:ℝ)+1 ≤ j.val := by exact_mod_cast ht
      nlinarith only [hu,sq_nonneg (((σ j).val:ℝ)-j.val+1)]
    · have hu : (j.val:ℝ)+1 ≤ (σ j).val := by exact_mod_cast ht
      nlinarith only [hu,sq_nonneg (((σ j).val:ℝ)-j.val-1)]
  rw [displacement]
  have hd := hl.trans (single_le_sum (f:=fun i => (((σ i).val:ℝ)-i.val)^2)
    (fun i _ => sq_nonneg _) (mem_univ j))
  exact add_le_add le_rfl ((le_mul_of_one_le_left (by positivity : 0 ≤ (q:ℝ)^3) hB).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hB) (by positivity)) hd))

theorem count_gap (hq : 4 ≤ q) :
    2 * (q.factorial:ℝ) * 2^q ≤ Real.exp ((q:ℝ)^3) := by
  have he : 1+q*q+q ≤ q^3 := by
    have h := Nat.mul_le_mul_left (q*q) hq
    have hh := Nat.mul_le_mul_left q hq
    rw [pow_succ,sq]
    omega
  have hb : (q.factorial:ℝ) ≤ (2:ℝ)^(q*q) := by
    rw [pow_mul]
    exact_mod_cast ((Nat.factorial_le_pow q).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le q))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb two_pos.le)
    (by positivity : 0 ≤ (2:ℝ)^q)).trans ?_
  rw [←pow_succ',←pow_add]
  have hi : q*q+1+q ≤ q^3 := by omega
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans
    ((pow_le_pow_left₀ two_pos.le (show 2 ≤ Real.exp 1 by simpa using Real.add_one_le_exp 1) _).trans_eq
      (by rw [←Real.exp_nat_mul,Nat.cast_pow,mul_one]))

def Calibrated (B : ℝ) (M : Matrix (Fin q) (Fin q) ℝ) :=
  ∀ i j, Real.exp (-cost B i j) ≤ M i j ∧ M i j ≤ 2*Real.exp (-cost B i j)

private theorem head_product {M : Matrix (Fin q) (Fin q) ℝ} (h : Calibrated B M) :
    Real.exp (-baseline q B) ≤ ∏ j, M j j := by
  rw [baseline,←sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun j _ => (Real.exp_pos _).le) (fun j _ => (h j j).1)

private theorem tail_product (hB : 1 ≤ B) {M : Matrix (Fin q) (Fin q) ℝ} (h : Calibrated B M)
    {σ : Equiv.Perm (Fin q)} (hσ : σ ≠ 1) :
    |((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ j, M (σ j) j| ≤
      2^q*Real.exp (-(baseline q B+(q:ℝ)^3)) := by
  have hn (j : Fin q) : 0 ≤ M (σ j) j :=
    (Real.exp_pos _).le.trans (h _ _).1
  have hs : |((Equiv.Perm.sign σ : ℤ):ℝ)|=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;> simp [h']
  rw [abs_mul,hs,one_mul,abs_of_nonneg (prod_nonneg (fun j _ => hn j))]
  apply (prod_le_prod (s:=univ) (fun j _ => hn j) (fun j _ => (h _ _).2)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Real.exp_sum,sum_neg_distrib]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (cost_gap hB hσ))) (by positivity)

/-- The product of the diagonal entries exceeds the competing
Leibniz mass by at least half its exponential lower bound. -/
theorem calibrated_det {M : Matrix (Fin q) (Fin q) ℝ}
    (hq : 4 ≤ q) (hB : 1 ≤ B) (h : Calibrated B M) :
    Real.exp (-baseline q B)/2 ≤ M.det := by
  let s := (univ : Finset (Equiv.Perm (Fin q))).erase 1
  let w (σ : Equiv.Perm (Fin q)) :=
    ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ j, M (σ j) j
  have hs : (s.card:ℝ) ≤ q.factorial := by
    exact_mod_cast (show s.card ≤ q.factorial by
      simpa only [Fintype.card_perm,Fintype.card_fin] using card_le_univ s)
  have ht : |∑ σ ∈ s, w σ| ≤ Real.exp (-baseline q B)/2 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s:=s) fun σ hσ =>
      tail_product hB h (ne_of_mem_erase hσ)).trans
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [neg_add,Real.exp_add,Real.exp_neg ((q:ℝ)^3)]
    have he := count_gap hq
    have hp := Real.exp_pos (-baseline q B)
    field_simp
    linarith only [he]
  have he : M.det=(∏ j, M j j)+∑ σ ∈ s, w σ := by
    rw [Matrix.det_apply']
    change ∑ σ, w σ=_
    rw [←add_sum_erase _ _ (mem_univ 1)]
    have h₁ : w 1=∏ j, M j j := by simp [w]
    rw [h₁]
  rw [he]
  linarith only [(abs_le.mp ht).1,head_product h]

theorem calibrated_lower {M : Matrix (Fin q) (Fin q) ℝ}
    (hq : 4 ≤ q) (hB : 1 ≤ B) (hb : B ≤ q) (h : Calibrated B M) :
    Real.exp (-(2*(q:ℝ)^7))/2 ≤ M.det :=
  (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (baseline_bound hB hb)))
    two_pos.le).trans (calibrated_det hq hB h)

#print axioms calibrated_lower

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## Gaussian samples near the far end of a calibrated line

Use Cauchy's bound on a fixed disk before separating the sample
nodes. This keeps the cost of their small spacing out of the
interpolation remainder. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open SpectralJets.MomentResponse.LinearSections
open SpectralJets.MomentResponse.LinearSections.Growth
variable {K q N : ℕ}
open MeasureTheory ProbabilityTheory
open SpectralJets.MomentResponse.LinearSections.Disorder

def Tested (q : ℕ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ tiny (q^8) ≤ |(f 0).re| ∧
    ∀ z : ℂ, ‖z‖ ≤ 3 → ‖f z‖ ≤ 2^(q^24)

private theorem smooth_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (f x).re) := by
  have hc : ContDiff ℂ (⊤ : ℕ∞) f := hf.contDiff
  exact Complex.reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem tested_bound {f : ℂ → ℂ} (h : Tested q f) (m : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (0+1)) :
    |iteratedDeriv m (fun u : ℝ => (f u).re) x| ≤
      m.factorial*2^(q^24)/(2:ℝ)^m := by
  rw [iteratedDeriv_eq_re_of_differentiableOn isOpen_univ h.1.differentiableOn
    isOpen_univ (fun _ _ => Set.mem_univ _) (fun _ _ => rfl) m (Set.mem_univ x)]
  apply (Complex.abs_re_le_norm _).trans
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0:ℝ) < 2) h.1.diffContOnCl
  intro z hz
  apply h.2.2
  have he := Metric.mem_sphere.mp hz
  rw [dist_eq_norm] at he
  have hn : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
  have ht := norm_add_le (z-(x:ℂ)) (x:ℂ)
  rw [sub_add_cancel,he,hn] at ht
  linarith only [ht,hx.2]

/-- A fixed disk suffices even when the mesh spacing tends to zero. -/
theorem few_nodes (hk : 1 ≤ K) (ht : K ≤ q^32) (hq : 1024 ≤ q)
    {f : ℂ → ℂ} (h : Tested q f) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < K^5) (hb : ∀ i ∈ s, |(f (node K i)).re| ≤ tiny (q^28)) :
    s.card ≤ q^25 := by
  classical
  by_contra! hn
  obtain ⟨t,hts,hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hn)
  let u := t.image (node K)
  have hu : u.card=q^25+1 := by
    rw [show u=t.image (node K) from rfl,card_image_of_injective _ (node_inj hk),hc]
  have hsub : ↑u ⊆ Set.Icc (0:ℝ) (0+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact node_mem hk (hs i (hts hi))
  have hd (x) (hx : x ∈ u) (y) (hy : y ∈ u) (hne : x ≠ y) : sep K ≤ |x-y| := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact separated_nodes hk (fun he => hne (by rw [he]))
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  have he (x : ℝ) (hx : x ∈ u) : |(f x).re| ≤ tiny (q^28) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hb i (hts hi)
  have ha := _root_.HTGeometry.abs_le_of_sampled_small (smooth_real h.1) hu hsub
    (show 0 < sep K by unfold sep;positivity) hd (tested_bound h _) he
    (show (0:ℝ) ∈ Set.Icc 0 (0+1) by simp)
  rw [Complex.ofReal_zero] at ha
  exact (grid_price hk ht hq rfl).not_ge (h.2.1.trans ha)

variable {I : Type} [Fintype I]

open scoped Classical in
theorem extrapolate (hk : 2 ≤ K) (hn : Fintype.card I ≤ 12*K)
    (hl : q^31 ≤ K) (ht : K ≤ q^32) (hq : 1024 ≤ q) (w : I → ℝ)
    (hw : energy w ≤ (K:ℝ)^21) (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (h : ∀ g, energy g ≤ 64*(K:ℝ) → ∃ f, Tested q f ∧
      ∀ j : ℕ, j < K^5 → step (mesh K j) w g ∈ E →
        |(f (node K j)).re| ≤ tiny (q^28)) :
    (law I).real E ≤ Real.exp 2 * (2/(K:ℝ)^2) := by
  apply average hk hn w hw E hE
  intro g hg
  obtain ⟨f,hf,hs⟩ := h g hg
  have hp : 0 < q := by omega
  refine le_trans (b:=q^25) ?_ ((Nat.pow_le_pow_right hp (by norm_num : 25 ≤ 31)).trans
    (hl.trans (Nat.le_self_pow (by norm_num) _)))
  exact few_nodes (by omega) ht hq hf (fun _ h => mem_range.mp (mem_filter.mp h).1)
    fun j h => hs j (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2

/-- Refresh just the chosen coordinates. Their complements stay
fixed throughout each extrapolation and may be arbitrary. -/
theorem refresh (hk : 2 ≤ K) (hn : Fintype.card I ≤ 12*K)
    (hl : q^31 ≤ K) (ht : K ≤ q^32) (hq : 1024 ≤ q) (w : I → ℝ)
    (hw : energy w ≤ (K:ℝ)^21) (D : I → Prop) [DecidablePred D]
    (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (h : ∀ x g : I → ℝ, energy g ≤ 64*(K:ℝ) → ∃ f, Tested q f ∧
      ∀ j : ℕ, j < K^5 → (fun i => if D i then step (mesh K j) w g i else x i) ∈ E →
        |(f (node K j)).re| ≤ tiny (q^28)) :
    law I E ≤ ENNReal.ofReal (Real.exp 2*(2/(K:ℝ)^2)) := by
  let a (i : I) : ℝ := if D i then 0 else 1
  let b (i : I) : ℝ := if D i then 1 else 0
  have hm := mix_law a b (fun i => by by_cases h : D i <;> simp [a,b,h])
  have he : MeasurableSet (mix a b ⁻¹' E) := hE.preimage hm.measurable
  rw [←hm.measure_preimage hE.nullMeasurableSet,Measure.prod_apply he]
  apply le_trans (lintegral_mono (g:=fun _ => ENNReal.ofReal (Real.exp 2*(2/(K:ℝ)^2))) ?_)
  · rw [lintegral_const,IsProbabilityMeasure.measure_univ,mul_one]
  intro x
  let S := Prod.mk x ⁻¹' (mix a b ⁻¹' E)
  have hs : MeasurableSet S := he.preimage (measurable_const.prodMk measurable_id)
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply extrapolate hk hn hl ht hq w hw S hs
  intro g hg
  obtain ⟨f,hf,hg'⟩ := h x g hg
  refine ⟨f,hf,fun j hj hu => hg' j hj ?_⟩
  have heq : (fun i => if D i then step (mesh K j) w g i else x i)=
      mix a b (x,step (mesh K j) w g) := by
    funext i
    by_cases h : D i <;> simp [mix,a,b,h]
  rw [heq]
  exact hu

#print axioms refresh
#print axioms extrapolate

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## Selecting rows after an exceptional population is removed

Interpret the determinant of the temperature averages as an
expectation over independent spectral indices. Losing mass δ
at each temperature costs at most qδ times a minor bound. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {q : ℕ}

def averageMatrix (p : Fin q → J → ℝ) (M : J → Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => ∑ x, p i x*M x j

def rows (M : J → Fin q → ℝ) (f : Fin q → J) :=
  Matrix.of fun i j => M (f i) j

def product (p : Fin q → J → ℝ) (f : Fin q → J) := ∏ i, p i (f i)

omit [DecidableEq J] in
theorem mean_det (p : Fin q → J → ℝ) (M : J → Fin q → ℝ) :
    (averageMatrix p M).det = ∑ f : Fin q → J, product p f * (rows M f).det := by
  rw [det_eq_sum_perm_row]
  simp only [averageMatrix,Matrix.of_apply]
  have he (σ : Equiv.Perm (Fin q)) : (∏ i, ∑ x, p i x*M x (σ i)) =
      ∑ f : Fin q → J, ∏ i, p i (f i) * M (f i) (σ i) := by
    exact Fintype.prod_sum (κ:=fun _ => J) (fun i x => p i x*M x (σ i))
  simp only [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [det_eq_sum_perm_row,mul_sum]
  exact sum_congr rfl fun σ _ => by
    rw [prod_mul_distrib,mul_left_comm]
    rfl

omit [DecidableEq J] in
theorem product_mean (p : Fin q → J → ℝ) (hs : ∀ i, ∑ x, p i x=1) :
    ∑ f, product p f=1 := by
  rw [show product p=(fun f => ∏ i, p i (f i)) from rfl,←Fintype.prod_sum
    (κ:=fun _ => J) p]
  simp only [hs,prod_const_one]

omit [DecidableEq J] in
theorem marginal (p : Fin q → J → ℝ) (hs : ∀ i, ∑ x, p i x=1)
    (i : Fin q) (g : J → ℝ) :
    (∑ f, product p f * g (f i))=∑ x, p i x*g x := by
  let a (j : Fin q) (x : J) := p j x*(if i=j then g x else 1)
  have h (j) : ∑ x, a j x=if i=j then ∑ x, p j x*g x else 1 := by
    by_cases h : i=j
    · simp only [a,if_pos h]
    simp only [a,if_neg h,mul_one,hs]
  have he := Fintype.prod_sum (κ:=fun _ => J) a
  simp only [h] at he
  rw [Fintype.prod_ite_eq] at he
  simp only [a,prod_mul_distrib,Fintype.prod_ite_eq] at he
  exact he.symm

def capacity (q : ℕ) : ℝ := q.factorial*2^q

theorem det_cap {A : Matrix (Fin q) (Fin q) ℝ} (h : ∀ i j, |A i j| ≤ 2) :
    |A.det| ≤ capacity q := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  have he (σ : Equiv.Perm (Fin q)) :
      |((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i, A (σ i) i| ≤ 2^q := by
    have hs : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
    rw [abs_mul,hs,one_mul,abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  refine (sum_le_sum fun σ _ => he σ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,capacity]

private theorem defect (S : Finset J) (p : Fin q → J → ℝ)
    (hs : ∀ i, ∑ x, p i x=1) {δ : ℝ}
    (hd : ∀ i, ∑ x ∈ Sᶜ, p i x ≤ δ) :
    ∑ f, product p f * ∑ i, (if f i ∈ S then (0:ℝ) else 1) ≤ q*δ := by
  classical
  simp only [mul_sum]
  rw [sum_comm]
  have he (i : Fin q) :
      ∑ f, product p f * (if f i ∈ S then (0:ℝ) else 1) ≤ δ := by
    rw [marginal p hs i (fun x => if x ∈ S then 0 else 1)]
    have h (x : J) : p i x * (if x ∈ S then 0 else 1) =
        if x ∈ Sᶜ then p i x else 0 := by
      by_cases hx : x ∈ S <;> simp [hx]
    simp_rw [h]
    rw [←sum_filter]
    have hh : univ.filter (·∈Sᶜ)=Sᶜ := by ext;simp
    rw [hh]
    exact hd i
  exact (sum_le_sum fun i _ => he i).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem select_rows (S : Finset J) (p : Fin q → J → ℝ) (M : J → Fin q → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hs : ∀ i, ∑ x, p i x=1)
    (hm : ∀ x j, |M x j| ≤ 2) {δ τ : ℝ} (hτ : 0 ≤ τ)
    (hd : ∀ i, ∑ x ∈ Sᶜ, p i x ≤ δ)
    (h : τ+(q*δ)*capacity q < |(averageMatrix p M).det|) :
    ∃ f, (∀ i, f i ∈ S) ∧ τ < |(rows M f).det| := by
  classical
  let b (f : Fin q → J) (i : Fin q) := if f i ∈ S then (0:ℝ) else 1
  have hc : 0 ≤ capacity q := by unfold capacity;positivity
  by_contra! hn
  have bound (f : Fin q → J) :
      |(rows M f).det| ≤ τ+(∑ i, b f i)*capacity q := by
    by_cases hf : ∀ i, f i ∈ S
    · simp only [b,if_pos (hf _),sum_const_zero,zero_mul,add_zero]
      exact hn f hf
    push Not at hf
    obtain ⟨j,hj⟩ := hf
    have he : 1 ≤ ∑ i, b f i := by
      have h₁ : b f j=1 := if_neg hj
      exact h₁.symm.le.trans (single_le_sum (f:=b f) (fun _ _ => by unfold b;split <;>norm_num)
        (mem_univ j))
    exact (det_cap (A:=rows M f) fun i j => hm (f i) j).trans
      ((le_mul_of_one_le_left hc he).trans (le_add_of_nonneg_left hτ))
  apply h.not_ge
  rw [mean_det]
  apply (abs_sum_le_sum_abs ..).trans
  have hb (f : Fin q → J) : |product p f*(rows M f).det| ≤
      product p f*τ+(product p f*∑ i, b f i)*capacity q := by
    have hh : 0 ≤ product p f := prod_nonneg fun i _ => hp i _
    rw [abs_mul,abs_of_nonneg hh,mul_assoc (product p f),←mul_add]
    exact mul_le_mul_of_nonneg_left (bound f) hh
  apply (sum_le_sum fun f _ => hb f).trans
  rw [sum_add_distrib,←sum_mul,←sum_mul,product_mean p hs,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (defect S p hs hd) hc)

#print axioms select_rows

/-- Solve for each column separately so the control varies
linearly with the required list of phase shifts. -/
def inverseAction (M : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) :=
  M.det⁻¹ • M.cramer v

theorem action {M : Matrix (Fin q) (Fin q) ℝ} (h : M.det ≠ 0) (v : Fin q → ℝ) :
    M *ᵥ inverseAction M v=v := by
  rw [inverseAction,Matrix.mulVec_smul,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
    inv_smul_smul₀ h]

theorem action_odd (M : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) :
    inverseAction M (-v)= -inverseAction M v := by
  rw [inverseAction,inverseAction,map_neg,smul_neg]

theorem action_continuous (M : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (inverseAction M) :=
  (M.cramer.continuous_of_finiteDimensional).const_smul _

theorem action_bound {M : Matrix (Fin q) (Fin q) ℝ} (hm : ∀ i j, |M i j| ≤ 2)
    {τ : ℝ} (hτ : 0 < τ) (hd : τ ≤ |M.det|) {v : Fin q → ℝ} (hv : ∀ j, |v j| ≤ 2)
    (j : Fin q) : |inverseAction M v j| ≤ capacity q/τ := by
  have hl : |(M.updateCol j v).det| ≤ capacity q := by
    apply det_cap
    intro a b
    by_cases h : b=j
    · subst b;simpa using hv a
    rw [Matrix.updateCol_ne h]
    exact hm a b
  rw [inverseAction,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    Matrix.cramer_apply,inv_mul_eq_div]
  exact div_le_div₀ (by unfold capacity;positivity) hl hτ hd

#print axioms action
#print axioms action_bound

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
