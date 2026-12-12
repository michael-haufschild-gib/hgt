import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Grid
import Mathlib.Analysis.Complex.ExponentialBounds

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

def block (K : ℕ) := Nat.find (show ∃ q : ℕ, K≤q^32 from
  ⟨K+1,(Nat.le_succ K).trans (Nat.le_self_pow (by norm_num) _)⟩)

theorem block_right (K : ℕ) : K≤(block K)^32 := Nat.find_spec _

theorem block_large (d : ℕ) :
    ∀ᶠ K in Filter.atTop, d≤block K := by
  filter_upwards [Filter.eventually_gt_atTop (d^32)] with K hK
  exact le_of_not_gt fun h => hK.not_ge ((block_right K).trans
    (Nat.pow_le_pow_left h.le _))

theorem block_left :
    ∀ᶠ K in Filter.atTop, (block K)^31≤K := by
  filter_upwards [block_large (2^32)] with K hK
  let q := block K
  have hp : 2≤q := le_trans (by norm_num) hK
  have hn : (q-1)^32 < K := by
    exact lt_of_not_ge (Nat.find_min (show ∃ q : ℕ, K≤q^32 from
      ⟨K+1,(Nat.le_succ K).trans (Nat.le_self_pow (by norm_num) _)⟩)
      (show q-1<block K by change q-1<q;omega))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^32)
  calc
    _ ≤ q*q^31 := Nat.mul_le_mul_right _ hK
    _ = q^32 := (pow_succ' q 31).symm
    _ ≤ (2*(q-1))^32 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^32*K := by rw [mul_pow];exact Nat.mul_le_mul_left _ hn.le

theorem exp_bound {x : ℝ} {a : ℕ} (h : x≤a) :
    Real.exp x ≤ 2^(2*a) := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [←mul_one (a:ℝ),Real.exp_nat_mul,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) a

def tiny (m : ℕ) := 1/(2:ℝ)^m

theorem tiny_pos (m : ℕ) : 0<tiny m := by unfold tiny;positivity

theorem tiny_anti {a b : ℕ} (h : a≤b) : tiny b ≤ tiny a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem tiny_ratio {a b c : ℕ} (h : a+c≤b) :
    (2:ℝ)^c*tiny b ≤ tiny a := by
  rw [tiny,tiny,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,
    ←pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem tiny_gap {a b : ℕ} (h : a+2≤b) : tiny b+tiny b < tiny a := by
  have he := tiny_ratio (a:=a) (b:=b) (c:=2) h
  linarith only [tiny_pos b,he]

def sep (K : ℕ) := 1/(2*(K:ℝ)^26)
def node (K i : ℕ) := (1+mesh K i)/2

theorem node_mem (hk : 1≤K) {i : ℕ} (hi : i<K^5) : node K i∈Set.Icc (0:ℝ) (0+1) := by
  have h := mesh_bounds hk hi
  have hn : 1/(K:ℝ)^21 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hk))
  unfold node
  constructor <;> linarith only [h.1,h.2,hn]

theorem separated_nodes (hk : 1≤K) {i j : ℕ} (h : i≠j) :
    sep K ≤ |node K i-node K j| := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  have he : node K i-node K j=((i:ℝ)-j)/(2*(K:ℝ)^26) := by
    unfold node mesh
    field_simp;ring
  rw [he,abs_div,abs_of_pos (by positivity : 0<2*(K:ℝ)^26)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [abs_sub_comm]
    exact le_trans (by linarith only [show (i:ℝ)+1≤j by exact_mod_cast h']) (le_abs_self _)
  exact le_trans (by linarith only [show (j:ℝ)+1≤i by exact_mod_cast h']) (le_abs_self _)

theorem node_inj (hk : 1≤K) : Function.Injective (node K) := by
  intro i j h
  by_contra hn
  have he := separated_nodes hk (i:=i) (j:=j) hn
  rw [h,sub_self,abs_zero] at he
  have hp : 0<(K:ℝ) := by exact_mod_cast hk
  exact (show 0<sep K by unfold sep;positivity).not_ge he

theorem grid_loss (hk : 1≤K) (ht : K≤q^32) (hq : 1024≤q) (hn : N=q^25) :
    (N+1:ℝ)*(2^N/(sep K^N*N.factorial)) ≤ 2^(q^27) := by
  have hp : 0<(K:ℝ) := by exact_mod_cast hk
  have hs : 0<sep K := by unfold sep;positivity
  have h₁ : 1 ≤ (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h₂ : (N+1:ℝ)≤2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N))
  have he : 2/sep K ≤ (2:ℝ)^(2+q*32*26) := by
    rw [sep,div_div_eq_mul_div,div_one,←mul_assoc,pow_add,pow_mul (2:ℝ) (q*32),pow_mul (2:ℝ) q]
    have ht' : (K:ℝ)≤((2:ℝ)^q)^32 := by
      exact_mod_cast ht.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le _)
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ hp.le ht' _) (by positivity) (by norm_num)
  have hx : N+(2+q*32*26)*N ≤ q^27 := by
    rw [hn,show q^27=q^2*q^25 from pow_add q 2 25]
    rw [show q^25+(2+q*32*26)*q^25=(1+(2+q*32*26))*q^25 by ring]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left q hq;rw [sq];omega)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hx)
  rw [pow_add, pow_mul]
  refine mul_le_mul h₂ ?_ (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_right
    (by positivity : 0≤sep K^N) h₁)).trans ?_
  rw [←div_pow]
  exact pow_le_pow_left₀ (by positivity) he _

/-- Both the interpolation term and the Cauchy remainder
fit below a quarter of the signal at the witness. -/
theorem grid_price (hk : 1≤K) (ht : K≤q^32) (hq : 1024≤q) (hn : N=q^25) :
    (N+1:ℝ)*(2^N/(sep K^N*N.factorial))*tiny (q^28) +
      (((N+1).factorial:ℝ)*2^(q^24)/2^(N+1))/(N+1).factorial < tiny (q^8) := by
  have h₀ : 0 < q := by omega
  have h₁ (m : ℕ) (hm : 9≤m) : q^8+2+q^m ≤ q^(m+1) := by
    have hp := Nat.pow_le_pow_right h₀ (show 8≤m by omega)
    have hl := (Nat.le_self_pow (show m≠0 by omega) q)
    have ht' := Nat.mul_le_mul_left (q^m) hq
    rw [pow_succ]
    omega
  refine lt_of_le_of_lt (add_le_add ?_ ?_) (tiny_gap (a:=q^8) (b:=q^8+2) le_rfl)
  · exact (mul_le_mul_of_nonneg_right (grid_loss hk ht hq hn)
      (tiny_pos _).le).trans (tiny_ratio (h₁ 27 (by norm_num)))
  · have hp : 0<((N+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have he : (((N+1).factorial:ℝ)*2^(q^24)/2^(N+1))/(N+1).factorial =
        2^(q^24)*tiny (N+1) := by
      unfold tiny;field_simp
    rw [he]
    exact tiny_ratio ((h₁ 24 (by norm_num)).trans (by rw [hn];omega))

#print axioms grid_price

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
