import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.Dyadic

/-! # Reading the full boundary partition from any one repeatedly composed state -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
open Filter Topology

theorem powers_atTop (p : ℕ+) (hp : 2 ≤ p) : Tendsto (fun k : ℕ => p^k) atTop atTop := by
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show 1<p.val from
    (show (1:ℕ)<2 by decide).trans_le hp)
  apply tendsto_atTop.2
  intro N
  filter_upwards [grow.eventually (eventually_ge_atTop N.val)] with k hk
  change N.val ≤ (p^k).val
  rwa [PNat.pow_coe]

/-- Sampling a decreasing nonnegative sequence once per fixed block preserves summability. -/
private theorem fixed_blocks {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (mono : Antitone f)
    (B : ℕ) (hb : 0 < B) :
    Summable (fun k : ℕ => f (B*(k+1))) ↔ Summable f := by
  let u := fun k : ℕ => B*(k+1)
  have inc : StrictMono u := fun _ _ hij => Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hb
  have delta (k : ℕ) : u (k+1) = u k+B := by unfold u; ring
  have diff : SuccDiffBounded 1 u := by
    intro k
    rw [delta (k+1),Nat.add_sub_cancel_left,delta k,Nat.add_sub_cancel_left,one_smul]
  have test := summable_schlomilch_iff_of_nonneg hf (fun _ _ _ h => mono h)
    (fun k => Nat.mul_pos hb (Nat.succ_pos k)) inc one_ne_zero diff
  have step (k : ℕ) : (((u (k+1) : ℕ) : ℝ) - (u k : ℝ)) * f (u k) = (B:ℝ)*f (u k) := by
    rw [delta,Nat.cast_add,add_sub_cancel_left]
  exact ((summable_mul_left_iff (by exact_mod_cast hb.ne' : (B:ℝ)≠0)).symm.trans
    (summable_congr step).symm).trans test

/-- Absolute convergence on the boundary is detected by successive powers of any one excited state. -/
theorem repeated_reading (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ)
    (p : ℕ+) (hp : 2 ≤ p) :
    traceDomain μ s ↔ Summable (fun k : ℕ => reading μ (p^k)) := by
  rw [dyadic_iff μ hr s hs]
  let f := fun k : ℕ => reading μ (2^k)
  have nn : ∀ k, 0 ≤ f k := fun k => reading_nonneg μ _
  have anti : Antitone f := fun _ _ h => reading_antitone μ hr
    (pow_le_pow_right' (show (1:ℕ+)≤2 from one_le) h)
  constructor
  · intro full
    exact full.of_nonneg_of_le (fun k => reading_nonneg μ _) (fun k =>
      reading_antitone μ hr (pow_le_pow_left' hp k))
  · intro observed
    have large := (powers_atTop 2 le_rfl).eventually (eventually_ge_atTop p)
    obtain ⟨B,hB,hpos⟩ := (large.and (eventually_gt_atTop (0:ℕ))).exists
    apply (fixed_blocks nn anti B hpos).mp
    apply observed.of_nonneg_of_le (fun k => nn _)
    intro k
    apply reading_antitone μ hr
    calc
      p^k ≤ ((2:ℕ+)^B)^k := pow_le_pow_left' hB k
      _ = 2^(B*k) := (pow_mul _ _ _).symm
      _ ≤ 2^(B*(k+1)) := pow_le_pow_right' (show (1:ℕ+)≤2 from one_le)
        (Nat.mul_le_mul_left B (Nat.le_succ k))

/-- Only squared norms of the actual outgoing states are needed for the test. -/
theorem repeated_probability (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ)
    (p : ℕ+) (hp : 2 ≤ p) : traceDomain μ s ↔
      Summable (fun k : ℕ => Real.sqrt (outputMass μ (splitBoundary μ : ℂ) (p^k))) := by
  rw [repeated_reading μ hr s hs p hp]
  apply summable_congr
  intro k
  rw [outputMass_eq]
  exact (Real.sqrt_sq (gain_nonnegative _ _ _)).symm

#print axioms repeated_probability
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
