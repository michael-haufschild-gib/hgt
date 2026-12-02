import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Odds

/-! # A strict uniform gap below half for contractive responses -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration

private theorem complementary {x : ℝ} (hx : x∈interior) : 1-x∈Shares :=
  ⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩

theorem population_inside {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) {x : ℝ} (hx : x∈interior) :
    population A x∈interior := by
  have a := weight_positive seq half (show x∈Shares from ⟨hx.1,hx.2.le⟩)
  have b := weight_positive seq half (complementary hx)
  exact ⟨div_pos a (add_pos a b),(div_lt_one (add_pos a b)).mpr (lt_add_of_pos_right _ b)⟩

theorem balanced_reading {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) :
    population A (1/2)=1/2 := by
  have read := odds_reading seq half (show (1:ℝ)∈Shares from ⟨zero_lt_one,le_rfl⟩)
  rwa [weight_one seq half,show (1:ℝ)+1=2 by norm_num] at read

private theorem weight_mono {A : ℝ → ℂ} (seq : sequential A) (bounded : contractive A) :
    MonotoneOn (ReferenceDuration.weight A) Shares := by
  intro x hx y hy le
  have ratio : x/y∈Shares := ⟨div_pos hx.1 hy.1,(div_le_one hy.1).mpr le⟩
  have h := weight_mul seq ratio hy
  rw [div_mul_cancel₀ _ hy.1.ne'] at h
  rw [h]
  exact mul_le_of_le_one_left (sq_nonneg _) (bounded _ ratio)

theorem population_mono {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (bounded : contractive A) :
    MonotoneOn (population A) interior := by
  intro x hx y hy le
  have xShare : x∈Shares := ⟨hx.1,hx.2.le⟩
  have yShare : y∈Shares := ⟨hy.1,hy.2.le⟩
  have mono := weight_mono seq bounded
  have h := mul_le_mul (mono xShare yShare le)
    (mono (complementary hy) (complementary hx) (sub_le_sub_left le 1))
    (sq_nonneg _) (sq_nonneg _)
  apply (div_le_div_iff₀ (add_pos (weight_positive seq half xShare) (weight_positive seq half (complementary hx)))
    (add_pos (weight_positive seq half yShare) (weight_positive seq half (complementary hy)))).mpr
  linarith only [h]

/-- The measured quarter-share population supplies a uniform margin, including for
a response of constant modulus. -/
theorem uniform_of_contractive {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (bounded : contractive A) :
    uniformError A := by
  let Q := population A
  have mono : MonotoneOn Q interior := population_mono seq half bounded
  have halfIn : (1/2:ℝ)∈interior := ⟨by norm_num,by norm_num⟩
  have quarter : (1/4:ℝ)∈interior := ⟨by norm_num,by norm_num⟩
  have qpos := (population_inside seq half quarter).1
  change 0 < Q (1/4) at qpos
  let e := max (1/4) (1/2-Q (1/4))
  have first : 1/4 ≤ e := le_max_left _ _
  have second : 1/2-Q (1/4) ≤ e := le_max_right _ _
  refine ⟨e,(by norm_num : (0:ℝ) ≤ 1/4).trans first,max_lt (by norm_num) (by linarith only [qpos]),?_⟩
  intro x hx
  have hhalf : x/2∈interior := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have qhalf : Q (1/2)=1/2 := balanced_reading seq half
  have middle := (mono hhalf halfIn (by linarith only [hx.2])).trans_eq qhalf
  have inc := mono hhalf hx (by linarith only [hx.1])
  change |Q (x/2)-Q x/2| ≤ e
  apply abs_le.mpr
  constructor
  · rcases le_total x (1/2) with low|high
    · have below := (mono hx halfIn low).trans_eq qhalf
      have positive : 0 < Q (x/2) := (population_inside seq half hhalf).1
      linarith only [first,below,positive]
    · have above := mono quarter hhalf (by linarith only [high])
      have one : Q x < 1 := (population_inside seq half hx).2
      linarith only [second,above,one]
  · linarith only [middle,inc,first]

#print axioms uniform_of_contractive

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
