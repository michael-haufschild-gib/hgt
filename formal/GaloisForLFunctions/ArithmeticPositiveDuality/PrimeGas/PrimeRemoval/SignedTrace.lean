import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.SignedVariation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentShellTrace

/-! # The alternating trace of finite measured energies in the critical strip -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

def signedPartition (s z : ℂ) (N : ℕ) :=
  ∑ i ∈ range N, (-1:ℂ)^i * coefficient s z N i

private theorem pairs (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (2*n), (-1:ℂ)^i * f i) = ∑ k ∈ range n, (f (2*k)-f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ (fun k => f (2*k)-f (2*k+1)) n]
    have even : (-1:ℂ)^(2*n)=1 := by rw [pow_mul]; norm_num
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero,pow_succ,even,one_mul]
    ring

theorem signed_pairs (s z : ℂ) (N : ℕ) :
    signedPartition s z N = ∑ k ∈ range N, signedPair s z N k := by
  calc
    _ = ∑ i ∈ range (2*N), (-1:ℂ)^i * coefficient s z N i := by
      apply sum_subset (range_mono (by omega : N≤2*N))
      intro i _ hi
      simp only [coefficient,if_neg (fun h => hi (mem_range.mpr h)),mul_zero]
    _ = _ := pairs (coefficient s z N) N

private theorem pair_limit {s z : ℂ} (hs : s.re=1/2) (k : ℕ) :
    Tendsto (fun N => signedPair s z N k) atTop (𝓝 (RiemannGaussian.pairedEtaCoreSummand z k)) := by
  rw [←adjacentDifference_eq,adjacentDifference,overlap_eq_heat,overlap_eq_heat]
  exact (coefficient_limit hs z (2*k)).sub (coefficient_limit hs z (2*k+1))

/-- First remove a fixed prefix of pairs. Its complement is bounded uniformly in the
energy cutoff, and the bound tends to zero as the prefix grows. -/
theorem measured_eta {s z : ℂ} (hs : s.re=1/2) (hz : 0<z.re) :
    Tendsto (signedPartition s z) atTop (𝓝 (RiemannGaussian.pairedEtaCore z)) := by
  let B (K : ℕ) := (‖z‖/z.re) * (Real.exp z.re * power (-z.re) (2*K))
  have doubles : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  have growing : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp doubles).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have decay : Tendsto B atTop (𝓝 0) := by
    simpa only [B,power,Function.comp_apply,mul_zero] using
      (((tendsto_rpow_neg_atTop hz).comp growing).const_mul (Real.exp z.re)).const_mul (‖z‖/z.re)
  have infinite := (RiemannGaussian.summable_pairedEtaCoreSummand hz).hasSum.tendsto_sum_nat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by linarith only [hε]
  obtain ⟨K,hK,bK⟩ := ((Metric.tendsto_nhds.mp infinite _ h3).and
    (decay.eventually_lt_const h3)).exists
  have initialSum := tendsto_finsetSum (range K) (fun k _ => pair_limit (z:=z) hs k)
  filter_upwards [Metric.tendsto_nhds.mp initialSum _ h3,eventually_ge_atTop K] with N close hN
  have tail : dist (signedPartition s z N) (∑ k ∈ range K, signedPair s z N k) ≤ B K := by
    rw [dist_eq_norm,signed_pairs,←sum_Ico_eq_sub _ hN]
    exact (paired_tail s hz hN N).trans
      (mul_le_mul_of_nonneg_left (coefficient_bound hs hz.le N (2*K)) (div_nonneg (norm_nonneg _) hz.le))
  have tri := dist_triangle (signedPartition s z N) (∑ k ∈ range K, signedPair s z N k)
    (RiemannGaussian.pairedEtaCore z)
  have tri2 := dist_triangle (∑ k ∈ range K, signedPair s z N k)
    (∑ k ∈ range K, RiemannGaussian.pairedEtaCoreSummand z k) (RiemannGaussian.pairedEtaCore z)
  change dist (∑ k ∈ range K, RiemannGaussian.pairedEtaCoreSummand z k) (RiemannGaussian.pairedEtaCore z) < ε/3 at hK
  linarith only [tail,tri,tri2,close,hK,bK]

/-- Throughout the open strip, the zero readings of the limiting signed measurement
on the isometry line are exactly the zeros of zeta. -/
theorem measured_zero_on_line {s : ℂ} (hs : s.re=1/2) (z : OpenStrip) :
    Tendsto (signedPartition s z.val) atTop (𝓝 0) ↔ riemannZeta z.val=0 := by
  rw [←adjacentTrace_zero_iff z,adjacentTrace_eq_eta]
  constructor
  · intro h
    exact tendsto_nhds_unique (measured_eta hs z.2.1) h
  · intro h
    exact h ▸ measured_eta hs z.2.1

#print axioms measured_eta
#print axioms measured_zero_on_line
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
