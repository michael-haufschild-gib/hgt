import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Signs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Fields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.RankEnergyPowerSum
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # High even moments on one frozen chain

Sign symmetrization leaves the Gaussian law unchanged. Before
averaging over the couplings, the fraction of exceptional signs
at order 2m is at most 2⁻ᵐ, independently of their magnitudes. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
noncomputable section
open Repulsion SpectralJets.MomentResponse.FiniteDates
variable {n : ℕ}

def moment (x : Coeff n) (m : ℕ) := ∑ i, (energies x i)^(2*m)

theorem moment_eq (x : Coeff n) (m : ℕ) :
    moment x m = ((generator x).val^(2*m)).trace.re := by
  rw [trace_pow_eq_sum_eigenvalues_pow (generator x).2.isHermitian,Complex.re_sum]
  simp only [moment,energies,←Complex.ofReal_pow,Complex.ofReal_re]

theorem moment_nonneg (x : Coeff n) (m : ℕ) : 0 ≤ moment x m :=
  sum_nonneg fun i _ => by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _

private theorem letter_sum (x : Coeff n) :
    series (fun l : PathLabel n => finitePauliMatrix (pathWord l)) x=(generator x).val := by
  rw [series,generator,pathHamiltonian_eq_sum]
  refine sum_congr rfl fun l _ => ?_
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rfl

private theorem trace_bound (A : MatPath n) :
    A.trace.re ≤ (2:ℝ)^(n+2)*‖A‖ := by
  rw [Matrix.trace,Complex.re_sum]
  apply (sum_le_sum (s:=univ) fun i _ =>
    (Complex.re_le_norm _).trans (norm_entry_le_l2_opNorm A i i)).trans_eq
  simp [Index,nsmul_eq_mul]

theorem sign_moment (x : Coeff n) (m : ℕ) :
    ∑ w, moment (signed x w) m ≤
      2^(n+2)*((Fintype.card (Signs (PathLabel n)):ℝ)*(2*m*variance x)^m) := by
  have h := even_sum (A:=fun l : PathLabel n => finitePauliMatrix (pathWord l))
    (fun _ => (norm_finitePauliMatrix _).le) x m
  simp_rw [letter_sum] at h
  simp only [moment_eq,←Complex.re_sum,←Matrix.trace_sum]
  exact (trace_bound _).trans (mul_le_mul_of_nonneg_left h (by positivity))

def marker (x : Coeff n) (m : ℕ) : ℝ := 2^(n+2)*(2*m*(1+variance x))^m
def excess (n m : ℕ) := {x : Coeff n | 2^m*marker x m < moment x m}

theorem measurable_excess (n m : ℕ) : MeasurableSet (excess n m) := by
  have hc : Continuous fun x : Coeff n => variance x :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow _
  have ht : Continuous fun x : Coeff n => moment x m := by
    simp_rw [moment_eq]
    exact Complex.continuous_re.comp ((LevelCurves.field_continuous n).pow _).matrix_trace
  exact (isOpen_lt (continuous_const.mul
    (continuous_const.mul ((continuous_const.mul (continuous_const.add hc)).pow _))) ht).measurableSet

theorem sign_variance (x : Coeff n) (w : Signs (PathLabel n)) :
    variance (signed x w)=variance x := by
  refine sum_congr rfl fun i _ => ?_
  cases h : w i <;> simp [signed,sign,h]

theorem marker_pos (x : Coeff n) (m : ℕ) : 0 < marker x m := by
  have hv : 0 ≤ variance x := sum_nonneg fun _ _ => sq_nonneg _
  cases m with
  | zero => simp [marker];positivity
  | succ => unfold marker;positivity

def event (n m : ℕ) (w : Signs (PathLabel n)) := (fun x : Coeff n => signed x w) ⁻¹' excess n m

theorem sign_count (x : Coeff n) (m : ℕ) :
    (∑ w, (event n m w).indicator (fun _ => (2:ℝ)^m) x) ≤ Fintype.card (Signs (PathLabel n)) := by
  have hv : 0 ≤ variance x := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ (marker_pos x m)
  rw [sum_mul]
  apply le_trans (b:=∑ w, moment (signed x w) m)
  · refine sum_le_sum fun w _ => ?_
    by_cases h : x ∈ event n m w
    · rw [Set.indicator_of_mem h]
      change 2^m*marker (signed x w) m < moment (signed x w) m at h
      rw [marker,sign_variance] at h
      exact h.le
    rw [Set.indicator_of_notMem h,zero_mul]
    exact moment_nonneg _ _
  apply (sign_moment _ _).trans
  unfold marker
  rw [mul_left_comm (2^(n+2):ℝ)]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem invariant (w : Signs (PathLabel n)) :
    MeasurePreserving (fun x : Coeff n => signed x w) (fieldLaw n) (fieldLaw n) := by
  refine measurePreserving_pi _ _ (f:=fun i r => sign w i*r) fun i => ?_
  unfold sign
  split
  · simp only [neg_one_mul]
    exact ⟨measurable_neg,ProbabilityTheory.gaussianReal_map_neg.trans (by rw [neg_zero])⟩
  simp only [one_mul]
  exact MeasurePreserving.id _

theorem tail (n m : ℕ) : (fieldLaw n).real (excess n m) * 2^m ≤ 1 := by
  let F (w : Signs (PathLabel n)) := (event n m w).indicator (fun _ => (2:ℝ)^m)
  have hs (w) : MeasurableSet (event n m w) :=
    (measurable_excess ..).preimage (invariant w).measurable
  have hi (w) : Integrable (F w) (fieldLaw n) := (integrable_const _).indicator (hs w)
  have he (w) : (∫ x, F w x ∂fieldLaw n) = (fieldLaw n).real (excess n m)*2^m := by
    unfold F
    rw [integral_indicator_const _ (hs w),smul_eq_mul]
    rw [event,(invariant w).measureReal_preimage (measurable_excess ..).nullMeasurableSet]
  let N : ℝ := Fintype.card (Signs (PathLabel n))
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h : (∫ x, ∑ w, F w x ∂fieldLaw n) ≤ ∫ _ : Coeff n, N ∂fieldLaw n :=
    integral_mono (integrable_finsetSum _ fun w _ => hi w) (integrable_const _) fun x => sign_count x m
  rw [integral_finsetSum _ fun w _ => hi w,integral_const,probReal_univ,one_smul] at h
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one N).symm) hn

open SpectralJets.MomentResponse.LinearSections

def order (L K : ℕ) := K/(L+1)+1

private theorem price (L K : ℕ) (hk : 0 < K) :
    1/(2:ℝ)^order L K ≤ (2^12*((L+1:ℕ):ℝ)^2)*(1/(K:ℝ)^2) := by
  let m := order L K
  have ha : K ≤ (L+1)*(m+1) := by
    have hh := Nat.mod_lt K (by omega : 0 < L+1)
    have hi := Nat.mod_add_div K (L+1)
    unfold m order
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  have hb : (K:ℝ) ≤ ((L+1:ℕ):ℝ)*2^(6+m/64) := by
    exact_mod_cast ha.trans (Nat.mul_le_mul_left (L+1) (binary_envelope m))
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans
  rw [mul_pow,←pow_mul,mul_comm (2^12:ℝ),mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (show (6+m/64)*2 ≤ 12+order L K by change _≤12+m;omega))
    (sq_nonneg _)

theorem gaussian_moments (L : ℕ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let x := draw (k+1) ω
      let m := order L (k+3)
      moment x m ≤ 2^m*marker x m := by
  let A (k : ℕ) := excess (k+1) (order L (k+3))
  have ht (k) : (fieldLaw (k+1)).real (A k) ≤ (2^12*((L+1:ℕ):ℝ)^2)*(1/((k+3:ℕ):ℝ)^2) :=
    ((le_div_iff₀ (by positivity : (0:ℝ) < 2^order L (k+3))).mpr (tail ..)).trans
      (price L _ (by omega))
  filter_upwards [Retimed.prefix_exclusion A _ (Eventually.of_forall ht)] with ω hw
  filter_upwards [hw] with k hk
  exact le_of_not_gt hk

#print axioms sign_moment
#print axioms tail
#print axioms gaussian_moments

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
