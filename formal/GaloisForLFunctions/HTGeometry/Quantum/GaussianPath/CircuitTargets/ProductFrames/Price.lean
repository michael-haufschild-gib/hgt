import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Density
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Rigid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Factors

/-! # Rotation cost of product gates seen on a frozen path

A one-spin gate contributes its distance from its central phase
divided by α, capped at one. Each bad triad costs one. On the rest
a single coupling-change bound controls the entire sum. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpanningDensity.ProductInputs Filter MeasureTheory Real

variable {n : ℕ}

theorem bounded_weight (ω : PathPauliDisorder) (U : Node n → Frame) (t : ℝ)
    (z : ℂ) (hz : ‖z‖=1) {α b r δ : ℝ} (hα : 0 < α) (hb : 1 ≤ b) (hr : 0 < r)
    (hu : ∀ l, |pathPauliDisorderShell ω n l| ≤ b) (hδ : 0 < δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t -
      z • (basisUnitary U).val‖^2 ≤ 2*(1-δ)) :
    mass α U ≤ 2 + weakCount n r ω + 3240*b^5*(3*(9261*π^2*b/δ))/r^5/α := by
  let u := pathPauliDisorderShell ω n
  let v := rotated U u
  let d (s : Node n) := weight α ‖(U s).val - center (U s) • (1:Spin)‖
  let w (i : ℕ) := (weak i r).indicator (1 : PathPauliDisorder → ℝ) ω
  have h₀ : 0 ≤ b := zero_le_one.trans hb
  have h (i : Fin n) : d i.succ.castSucc ≤ w i.val + 3240*b^5*loss u v i/r^5/α := by
    by_cases hi : ω ∈ weak i.val r
    · have hl := (local_losses u v i).1
      rw [show w i.val = 1 from Set.indicator_of_mem hi _]
      exact (weight_le ..).trans (le_add_of_nonneg_right (by positivity))
    have hg : r^5 ≤ |(device u i).det| := le_of_not_gt hi
    rw [show w i.val = 0 from Set.indicator_of_notMem hi _,zero_add]
    exact (min_le_right ..).trans (div_le_div_of_nonneg_right
      (local_spin u U i hb hu (pow_pos hr _) hg) hα.le)
  have hsum := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,←Finset.sum_div,←Finset.sum_div,←Finset.mul_sum,
    Fin.sum_univ_eq_sum_range w] at hsum
  have hc : ∑ l, |u l-v l| ≤ 9261*π^2*b/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    exact SparseWords.coupling_change_of_intertwiner u v (basisUnitary U).2
      (conjugated U u) t z hz hδ.le hfit hu
  have hl := (total_loss u v).trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤3))
  have hi : ∑ i : Fin n, d i.succ.castSucc ≤ weakCount n r ω +
      3240*b^5*(3*(9261*π^2*b/δ))/r^5/α := by
    apply hsum.trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)) hα.le)
  change ∑ s, d s ≤ _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have h₁ : d 0 ≤ 1 := weight_le ..
  have h₂ : d (Fin.last (n+1)) ≤ 1 := weight_le ..
  change d 0 + (∑ i : Fin n, d i.succ.castSucc) + d (Fin.last (n+1)) ≤ _
  linarith only [hi,h₁,h₂]

def resolution (K : ℕ) := (√(K:ℝ))⁻¹

private theorem field_size {B : ℝ} (hB : 0 < B) {K : ℕ} (hK : 1 ≤ K) (hBK : B ≤ K)
    {x : ℝ} (hx : x^2 ≤ 4*log (B*K)) : |x| ≤ 4*logScale (Nat.log 2 K) := by
  let j := Nat.log 2 K
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h₂ : (K:ℝ) ≤ 2^(j+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1<2) K).le
  have hl : log K ≤ logScale j := by
    apply (Real.log_le_log hp h₂).trans
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    exact mul_le_of_le_one_right (by positivity) ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num))
  rw [Real.log_mul hB.ne' hp.ne'] at hx
  have hb := (Real.log_le_log hB hBK).trans hl
  change |x| ≤ 4*logScale j
  apply (sq_le_sq₀ (abs_nonneg _) (by have := logScale_pos j; positivity)).mp
  rw [sq_abs]
  nlinarith only [hx,hb,hl,logScale_ge j,sq_nonneg (logScale j - 1)]

private theorem log_price {C : ℝ} (hc : 0 < C) (q : ℕ) :
    ∀ᶠ K : ℕ in atTop, C * logScale (Nat.log 2 K)^q ≤ (K:ℝ) := by
  have hs := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) q
    (by norm_num : 1 < (2:ℝ))).bound (show 0 < 1/(2*C) by positivity)
  filter_upwards [binary_tendsto.eventually ((tendsto_add_atTop_nat 1).eventually hs),
    eventually_ge_atTop 1] with K hk hK
  let j := Nat.log 2 K
  have h : logScale j^q ≤ 1/(2*C)*2^(j+1) := by
    simpa only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_pow,abs_of_nonneg
      (by positivity : 0 ≤ ((j:ℝ)+1)),abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),logScale,j] using hk
  apply le_trans _ (show (2:ℝ)^j ≤ K by exact_mod_cast Nat.pow_log_le_self 2 (by omega : K≠0))
  apply (mul_le_mul_of_nonneg_left h hc.le).trans_eq
  rw [pow_succ]
  field_simp

private def constant : ℝ := 3240*4^6*3*9261*π^2

private theorem cost_price :
    ∀ᶠ K : ℕ in atTop, let j := Nat.log 2 K
      2 ≤ (K:ℝ)/logScale j^4 ∧ constant*logScale j^36*√(K:ℝ) ≤ (K:ℝ)/logScale j^4 := by
  filter_upwards [log_price (by norm_num : 0 < (2:ℝ)) 4,
    log_price (by unfold constant; positivity : 0 < constant^2) 80] with K h₁ h₂ j
  have h := logScale_pos j
  refine ⟨(le_div_iff₀ (by positivity)).mpr h₁,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have hq : constant * logScale j^40 ≤ √(K:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,←pow_mul]
    exact h₂
  apply le_trans (le_of_eq (by ring : constant*logScale j^36*√(K:ℝ)*logScale j^4 =
    constant*logScale j^40*√(K:ℝ)))
  exact (mul_le_mul_of_nonneg_right hq (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

/-- All times and all choices of product frame, right up to the
squared chord threshold two. -/
theorem gaussian_rotations :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, let K := n+2
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ (U : Fin K → Frame) (t : ℝ) (z : ℂ), ‖z‖=1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ‖unitaryEvolution H t-z • (basisUnitary U).val‖^2 ≤ 2*(1-δ) →
        δ * mass (resolution K) U ≤ 4*(K:ℝ)/logScale (Nat.log 2 K)^4 := by
  obtain ⟨B,hB,hA⟩ := SparseWords.gaussian_pauli_transverse_local
  filter_upwards [hA,few_weak] with ω hω hweak
  filter_upwards [hω,hweak,(tendsto_add_atTop_nat 2).eventually cost_price,
    eventually_ge_atTop ⌈B⌉₊] with n hn hw hp hN K H U t z hz δ hδ hδ' hfit
  let j := Nat.log 2 K
  have hJ := logScale_ge j
  have hJ' := logScale_pos j
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hBK : B ≤ K := (Nat.le_ceil B).trans (Nat.cast_le.mpr (by dsimp [K]; omega))
  have hu (l) : |pathPauliDisorderShell ω n l| ≤ 4*logScale j :=
    field_size hB hK hBK (hn.1 l)
  have h := bounded_weight (b:=4*logScale j) ω U t z hz (show 0 < resolution K by unfold resolution; positivity)
    (by linarith only [hJ]) (cut_pos j) hu hδ hfit
  have he : δ*(3240*(4*logScale j)^5*(3*(9261*π^2*(4*logScale j)/δ))/(cut j)^5/resolution K) =
      constant*logScale j^36*√(K:ℝ) := by
    unfold resolution constant cut
    field_simp
  have ha := mul_le_mul_of_nonneg_left h hδ.le
  rw [mul_add,he] at ha
  have h₀ : 0 ≤ weakCount n (cut j) ω :=
    sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  apply ha.trans
  apply (add_le_add (mul_le_of_le_one_left (by positivity) hδ') hp.2).trans
  change 2+weakCount n (cut j) ω + (K:ℝ)/logScale j^4 ≤ 4*(K:ℝ)/logScale j^4
  rw [mul_div_assoc]
  change weakCount n (cut j) ω ≤ 2*(K:ℝ)/logScale j^4 at hw
  rw [mul_div_assoc] at hw
  have he' : 2 ≤ (K:ℝ)/logScale j^4 := hp.1
  linarith only [he',hw]

#print axioms bounded_weight
#print axioms gaussian_rotations

end
end GaloisForLFunctions.HTGeometry.ProductFrames
