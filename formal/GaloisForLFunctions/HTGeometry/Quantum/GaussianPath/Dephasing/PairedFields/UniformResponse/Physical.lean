import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Support
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Base
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich

/-! # Uniform quadratic response of a frozen Gaussian Hamiltonian

The exceptional set depends only on the prefix. Both the perturbation
of the coefficients and the evolution time may depend on the draw. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
noncomputable section
open Repulsion
variable {n : ℕ}

/-! ## Resampling one coefficient -/

section Slices
open ProbabilityTheory Set SpectralEdge
open private resample resample_law from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear

private def line (j : PathLabel n) (x : Coeff n) (t : ℝ) : Coeff n :=
  fun i => if i=j then t else x i

private theorem line_step (j : PathLabel n) (x : Coeff n) (t h : ℝ) :
    along (line j x t) j h = line j x (t+h) := by
  funext i
  by_cases hi : i=j <;> simp [along,line,hi]

private theorem line_exception {f : Coeff n → ℝ} {p : Coeff n → Coeff n}
    {A L : ℝ} (ha : 0 < A) (hl : ∀ x j, |p x j| ≤ L) (hs : UniformResponse.supports f p)
    (j : PathLabel n) (x : Coeff n) :
    volume (line j x ⁻¹' exception f A j) ≤ ENNReal.ofReal (16*L/A) := by
  let g t := p (line j x t) j
  have hm (t u : ℝ) : f (line j x t)+g t*(u-t) ≤ f (line j x u) := by
    have h := hs (line j x t) (line j x u)
    rw [Finset.sum_eq_single j] at h
    · simpa only [line,if_true,g] using h
    · intro i _ hi
      simp only [line,if_neg hi,sub_self,mul_zero]
    · simp
  apply le_trans _ (maximal (f:=f ∘ line j x) (g:=g) ha (fun t => hl _ j) hm)
  apply measure_mono
  rintro t ⟨r,hr,h⟩
  refine ⟨r,hr,?_⟩
  rw [line_step,line_step,←sub_eq_add_neg t r] at h
  exact h

private theorem normal_le (s : Set ℝ) : gaussianReal 0 1 s ≤ volume s := by
  apply (gaussianReal_le_densityPeak_smul_volume s).trans
  rw [Measure.smul_apply,smul_eq_mul]
  apply mul_le_of_le_one_left'
  apply ENNReal.ofReal_le_one.mpr
  rw [gaussianDensityPeak,←one_div]
  exact (one_div_le_one_div_of_le one_pos (Real.le_sqrt_of_sq_le
    (by linarith only [Real.pi_gt_three]))).trans_eq (by norm_num)

theorem price {f : Coeff n → ℝ} {p : Coeff n → Coeff n}
    {A L : ℝ} (hf : Continuous f) (ha : 0 < A) (hl : ∀ x j, |p x j| ≤ L)
    (hs : UniformResponse.supports f p) (j : PathLabel n) :
    (fieldLaw n).real (exception f A j) ≤ 16*L/A := by
  have hL := (abs_nonneg _).trans (hl 0 j)
  have hp : 0 ≤ 16*L/A := by positivity
  have hE := (exception_open hf A j).measurableSet
  have hm := resample_law j
  rw [←show (pairLaw n).real (resample j ⁻¹' exception f A j) =
      (fieldLaw n).real (exception f A j) from
    congrArg ENNReal.toReal (hm.measure_preimage hE.nullMeasurableSet)]
  refine le_trans (sliced_field_bound _ (hE.preimage hm.measurable) ∅ hp ?_)
    (by rw [measureReal_empty,zero_add])
  intro x _
  let F := line j x ⁻¹' exception f A j
  have hF : MeasurableSet F := hE.preimage (measurable_pi_lambda (line j x) fun i => by
    by_cases hi : i=j <;> simp only [line,hi,↓reduceIte] <;> fun_prop)
  have he : {g : Coeff n | (fun i => (x i,g i)) ∈ resample j ⁻¹' exception f A j} =
      (fun g => g j) ⁻¹' F := by
    ext g
    change resample j (fun i => (x i,g i)) ∈ exception f A j ↔ line j x (g j) ∈ exception f A j
    rw [show resample j (fun i => (x i,g i))=line j x (g j) by
      funext i; by_cases hi : i=j <;> simp [resample,line,hi]]
  have heval := measurePreserving_eval (fun _ : PathLabel n => gaussianReal 0 1) j
  rw [he,Measure.real,heval.measure_preimage hF.nullMeasurableSet]
  exact ENNReal.toReal_le_of_le_ofReal hp ((normal_le F).trans (line_exception ha hl hs j x))

theorem failure {f : Coeff n → ℝ} {p : Coeff n → Coeff n}
    {A L : ℝ} (hf : Continuous f) (ha : 0 < A) (hl : ∀ x j, |p x j| ≤ L)
    (hs : UniformResponse.supports f p) :
    (fieldLaw n).real {x | ∃ y, A*mass y^2 < rise f x y} ≤
      Fintype.card (PathLabel n)*(16*L/A) := by
  have he : {x | ∃ y, A*mass y^2 < rise f x y} ⊆ ⋃ j, exception f A j := by
    rintro x ⟨y,hy⟩
    by_contra h
    exact hy.not_ge (uniform hs x (fun j hm => h (Set.mem_iUnion.mpr ⟨j,hm⟩)) y)
  apply (measureReal_mono he).trans ((measureReal_iUnion_fintype_le _).trans _)
  apply (Finset.sum_le_sum (fun j _ => price hf ha hl hs j)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms failure
end Slices

/-! ## Bounded spectral slopes -/

open private can_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Spread
open private continuous_field_spread from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.GaussianFields

def variation (x : Coeff n) := spectralSpread (generator x)
def localValue (x : Coeff n) (l : PathLabel n) (i : Index n) := (matrix x l i i).re
def slope (x : Coeff n) (l : PathLabel n) := 2*score (energies x) (localValue x l)

theorem continuous_variation (n : ℕ) : Continuous (variation (n:=n)) :=
  continuous_field_spread n

theorem local_bound (x : Coeff n) (l : PathLabel n) (i : Index n) :
    |localValue x l i| ≤ 1 := by
  let U := (generator x).2.isHermitian.eigenvectorUnitary
  have hu : ‖U.val‖ ≤ 1 := (CStarRing.norm_of_mem_unitary U.2).le
  apply (Complex.abs_re_le_norm _).trans ((norm_entry_le_l2_opNorm _ i i).trans _)
  exact (l2_opNorm_star_conj_le hu _).trans_eq (norm_finitePauliMatrix _)

theorem slope_bound (x : Coeff n) (l : PathLabel n) :
    |slope x l| ≤ 2*((2:ℝ)^(n+2))^2 := by
  let D : ℝ := 2^(n+2)
  have hd : (Fintype.card (Index n):ℝ) = D := by simp [Index,D]
  have hp (i : Index n) : |position (energies x) i| ≤ D := by
    rw [position]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _ : Index n, (1:ℝ))
    · refine Finset.sum_le_sum fun j _ => ?_
      unfold side
      split_ifs <;> norm_num
    · rw [sum_const,card_univ,nsmul_eq_mul,hd,mul_one]
  rw [slope,abs_mul,abs_of_pos two_pos,score]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Index n, D*1)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hp i) (local_bound x l i) (abs_nonneg _) (by unfold D; positivity)
  · rw [sum_const,card_univ,nsmul_eq_mul,hd,mul_one,sq]

theorem diagonal_form (x y : Coeff n) (i : Index n) :
    diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary (generator y).val i =
      ∑ l, y l*localValue x l i := by
  change (perturbation x y i i).re = _
  rw [linear_field,Complex.re_sum]
  simp only [Complex.re_ofReal_mul,localValue]

private theorem charge (x y : Coeff n) :
    ∑ l, slope x l*y l =
      2*score (energies x) (diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
        (generator y).val) := by
  simp only [slope,score,diagonal_form,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  ring

theorem slope_supports (n : ℕ) : UniformResponse.supports (variation (n:=n)) slope := by
  intro x y
  have hh : (∑ l, slope x l*x l)=variation x := by
    rw [charge]
    have he : diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
        (generator x).val = energies x := by
      funext i
      change (frame (generator x) (generator x).val i i).re = _
      rw [frame_self,levels,diagonal_apply_eq,Complex.ofReal_re]
      rfl
    rw [he]
    exact contact (energies x)
  simp only [mul_sub,sum_sub_distrib,hh]
  rw [show variation x+((∑ l, slope x l*y l)-variation x)=(∑ l, slope x l*y l) by ring,charge]
  exact (Repulsion.supports _ _).trans (can_test _ _)

#print axioms slope_supports
#print axioms slope_bound

/-! ## Prediction for adaptive fields -/

open private time_bound from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates

def rate (n : ℕ) := ((2:ℝ)^(n+2))^2 * ((n+2:ℕ):ℝ)^3

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem spread_tail (n : ℕ) :
    (fieldLaw n).real {x | ∃ y, rate n*mass y^2 < rise variation x y} ≤
      384*(1/((n+2:ℕ):ℝ)^2) := by
  apply (failure (continuous_variation n) (rate_pos n) slope_bound (slope_supports n)).trans
  apply (mul_le_mul_of_nonneg_right (SpectralJets.MomentResponse.FiniteDates.field_count n)
    (div_nonneg (by positivity) (rate_pos n).le)).trans_eq
  unfold rate
  field_simp
  ring

theorem gaussian_spread :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ y : Coeff n, rise variation (draw n ω) y ≤ rate n*mass y^2 := by
  let S (n : ℕ) := {x : Coeff n | ∃ y : Coeff n, rate n*mass y^2 < rise variation x y}
  let A n := draw n ⁻¹' S n
  have hb (n : ℕ) : pathPauliDisorderLaw (A n) ≤
      ENNReal.ofReal (384*(1/((n+2:ℕ):ℝ)^2)) := by
    apply (Measure.le_map_apply (μ:=pathPauliDisorderLaw)
      (BlockDilations.prefix_measure n).measurable.aemeasurable (S n)).trans
    rw [(BlockDilations.prefix_measure n).map_eq]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
      (spread_tail n)
  have hs := ((summable_nat_add_iff 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))).mul_left 384
  have hav : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n in atTop, ω ∉ A n := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb)
  filter_upwards [hav] with ω hw
  filter_upwards [hw] with n hn
  exact fun y => le_of_not_gt fun h => hn ⟨y,h⟩

theorem paired (x y : Coeff n) (t : ℝ) :
    predictionError (generator x) (generator (x+y)) t +
      predictionError (generator x) (generator (x-y)) t ≤
        2 * |t| * rise variation x y := by
  let z : FieldPair n := fun i => (x i,y i)
  have hp : rotated 1 1 z = x+y := by funext i; simp [rotated,z]
  have hm : rotated 1 (-1) z = x-y := by funext i; simp [rotated,z,sub_eq_add_neg]
  have h := time_bound (by norm_num : (0:ℝ)≤1) 1 z t
  rw [pairedError,excess,hp,hm,mul_one] at h
  exact h

/-- Squared Hilbert–Schmidt error for the affine prediction, charged
simultaneously to both signs of each perturbation. -/
theorem gaussian_prediction :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (y : Coeff n) (t : ℝ),
        let x := draw n ω
        predictionError (generator x) (generator (x+y)) t +
          predictionError (generator x) (generator (x-y)) t ≤
          2 * |t| * (rate n*mass y^2) := by
  filter_upwards [gaussian_spread] with ω hw
  filter_upwards [hw] with n hn
  exact fun y t => (paired _ y t).trans (mul_le_mul_of_nonneg_left (hn y) (by positivity))

#print axioms gaussian_spread
#print axioms gaussian_prediction

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
