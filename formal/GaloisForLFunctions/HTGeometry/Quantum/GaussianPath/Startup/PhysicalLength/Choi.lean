import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Tests
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.TuranNazarovChoiBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.AffineSignal

/-! # Simultaneous determinantal equations for a circuit

One alternating vector contains all minors of a fixed size,
including repetitions. The same phase-corrected circuit vector
is annihilated at every cheap cut. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open AccuracyScales.TenthPlateau
open private norm_matrixNormalizedChoi_of_mem_unitary norm_pureTensorPower_of_mem_unitary
  norm_choi_sub_le_opNorm from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.TuranNazarovChoiBounds
open private norm_pureTensorPower_sub_le from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.DeterminantalCircuitBarriers

def state (r : ℕ) (U : Reg n) : Vec n r :=
  finitePureTensorPowerEuclidean r (matrixNormalizedChoi U)

theorem state_apply (r : ℕ) (U : Reg n) (x : Sample n r) :
    state r U x = ∏ i, matrixNormalizedChoi U (x i) := rfl

theorem unit_state (r : ℕ) {U : Reg n} (hu : U ∈ unitary _) :
    ‖state r U‖=1 := norm_pureTensorPower_of_mem_unitary r hu

theorem state_le (r : ℕ) (U : Reg n) : ‖state r U‖ ≤ ‖U‖^r := by
  let u : EuclideanSpace ℂ (Pair n) := WithLp.toLp 2 (matrixNormalizedChoi U)
  have h : ‖u‖ ≤ ‖U‖ := by
    have hz : (WithLp.toLp 2 (matrixNormalizedChoi (0 : Reg n)) : EuclideanSpace ℂ (Pair n)) = 0 := by
      ext a
      simp [matrixNormalizedChoi]
    simpa only [hz,sub_zero] using norm_choi_sub_le_opNorm U 0
  apply le_of_sq_le_sq _ (by positivity)
  rw [state,norm_sq_finitePureTensorPowerEuclidean_eq_pow,←pow_mul ‖U‖ r 2,mul_comm r,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h _) _

theorem state_lipschitz (r : ℕ) {U V : Reg n} (hu : U ∈ unitary _) (hv : V ∈ unitary _) :
    ‖state r U - state r V‖ ≤ r * ‖U-V‖ := by
  let X (A : Reg n) : EuclideanSpace ℂ (Pair n) := WithLp.toLp 2 (matrixNormalizedChoi A)
  exact (norm_pureTensorPower_sub_le r (X U) (X V)
    (norm_matrixNormalizedChoi_of_mem_unitary hu) (norm_matrixNormalizedChoi_of_mem_unitary hv)).trans
    (mul_le_mul_of_nonneg_left (norm_choi_sub_le_opNorm U V) (Nat.cast_nonneg _))

theorem alternating_sample (S : Finset (Fin n)) (U : Reg n) (x : Sample n r) :
    alt S (state r U) x =
      (Matrix.of fun i j => matrixNormalizedChoi U (joint S (x i) (x j))).det := by
  rw [alt_apply,Matrix.det_apply']
  rfl

private def restrict (S : Finset (Fin n)) (x : Pair n) :
    (S → Bool) × (S → Bool) := (fun j => x.1 j.val,fun j => x.2 j.val)

private theorem assemble (S : Finset (Fin n)) (x y : Pair n) :
    (mergeSplitConfig S (restrict S x).1 (restrict Sᶜ y).1,
      mergeSplitConfig S (restrict S x).2 (restrict Sᶜ y).2) = joint S x y := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mergeSplitConfig,restrict,joint,pick,h]

private def probe (S : Finset (Fin n)) (x : Sample n r) (i : Fin r) (p : (S → Bool) × (S → Bool)) :
    ℂ := if p=restrict S (x i) then 1 else 0

private theorem probes (S : Finset (Fin n)) (U : Reg n) (x : Sample n r) :
    normalizedChoiSubmatrix S (probe S x) (probe Sᶜ x) U =
      Matrix.of fun i j => matrixNormalizedChoi U (joint S (x i) (x j)) := by
  ext i j
  rw [Matrix.of_apply,←assemble]
  have hcard : (Fintype.card (Bits n):ℝ) = (2:ℝ)^n := by simp [Bits]
  rw [matrixNormalizedChoi]
  simp only [normalizedChoiSubmatrix,probe,apply_ite star,star_one,star_zero,
    ite_mul,one_mul,zero_mul,normalizedBipartiteChoi]
  rw [Finset.sum_eq_single_of_mem (restrict S (x i)) (mem_univ _) (fun a _ h => by
    simp only [if_neg h,sum_const_zero])]
  simp only [if_true,Fintype.sum_ite_eq']
  change _ = _ / (Real.sqrt (Fintype.card (Bits n):ℝ):ℂ)
  rw [hcard,div_eq_mul_inv,mul_comm]

theorem killed {k : ℕ} (hm : 4^k < r) {C : TwoQubitCircuit n} {S : Finset (Fin n)}
    (hc : crossCutGateCount S C ≤ k) (z : ℂ) :
    alt S (state r (z • C.eval.val)) = 0 := by
  apply PiLp.ext
  intro x
  rw [alternating_sample,← probes]
  exact crossCut_choiMinor_eq_zero S hm _ _ C hc z

theorem unit_circuit {z : ℂ} (hz : ‖z‖=1) (C : TwoQubitCircuit n) :
    z • (C.eval : Reg n) ∈ unitary (Reg n) := by
  rw [Unitary.mem_iff]
  have hc := Unitary.mem_iff.mp C.eval.2
  have he : conj z*z=1 := by rw [Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  exact ⟨by rw [star_smul,smul_mul_smul_comm,Complex.star_def,he,hc.1,one_smul],
    by rw [star_smul,smul_mul_smul_comm,Complex.star_def,mul_comm,he,hc.2,one_smul]⟩

theorem overlap (r : ℕ) {U V : Reg n} (hu : U ∈ unitary _) (hv : V ∈ unitary _)
    {ε : ℝ} (hε : ε^2 < 2) (he : ‖U-V‖ ≤ ε) :
    (1-ε^2/2)^r ≤ ‖inner ℂ (state r V) (state r U)‖ := by
  have h := (re_and_norm_inner_ge_of_unit_sub_le (norm_matrixNormalizedChoi_of_mem_unitary hv)
    (norm_matrixNormalizedChoi_of_mem_unitary hu) ((norm_nonneg _).trans he)
    ((norm_choi_sub_le_opNorm V U).trans (by rwa [norm_sub_rev]))).2 hε.le
  rw [state,state,inner_finitePureTensorPowerEuclidean_eq_pow,norm_pow]
  exact pow_le_pow_left₀ (by linarith only [hε]) h _

def reading (r : ℕ) (S : Finset (Fin n)) (U : Reg n) : ℝ := (signal S (state r U)).re

theorem reading_lipschitz (r : ℕ) (S : Finset (Fin n))
    {U V : Reg n} (hu : U ∈ unitary _) (hv : V ∈ unitary _) :
    |reading r S U-reading r S V| ≤ 2*price r*(r*‖U-V‖) := by
  unfold reading
  rw [←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    ((signal_lipschitz (unit_state _ hu) (unit_state _ hv) S).trans
    (mul_le_mul_of_nonneg_left (state_lipschitz _ hu hv) (by have := price_pos r; positivity)))

theorem reading_positive (S : Finset (Fin n)) (U : Reg n)
    (x : Sample n r) (h : alt S (state r U) x ≠ 0) : 0 < reading r S U := by
  have hne : alt S (state r U) ≠ 0 := fun he => h (by rw [he];rfl)
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have he := congrArg Complex.re (signal_norm S (state r U))
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←Complex.ofReal_pow,Complex.ofReal_re] at he
  exact pos_of_mul_pos_right (he.symm ▸ hp) (price_pos r).le

#print axioms killed
#print axioms overlap
#print axioms reading_positive

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## A uniform detector for large Schmidt rank

The alternating expectation continues holomorphically by sending its
bra backwards in time. Its growth is independent of all spectator spins. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open AccuracyScales.TenthPlateau
open SpanningDensity.FixedHorizon MeasureTheory ProbabilityTheory
open private prop prop_analytic prop_star from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.TraceResponse
open private shiftField from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.AffineSignal

private def entry (i j : Bits n) : Reg n →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

private theorem holomorphic (r : ℕ) (S : Finset (Fin n)) (U V : ℂ → Reg n)
    (hu : Differentiable ℂ U) (hv : Differentiable ℂ V) :
    Differentiable ℂ (fun z => inner ℂ (state r (star (V z))) (alt S (state r (U z)))) := by
  have du (i j : Bits n) : Differentiable ℂ (fun z => U z i j) :=
    (entry i j).differentiable.comp hu
  have dv (i j : Bits n) : Differentiable ℂ (fun z => V z i j) :=
    (entry i j).differentiable.comp hv
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    alt_apply,state_apply,star_prod,matrixNormalizedChoi,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,star_div₀,star_star]
  refine Differentiable.fun_sum fun x _ => Differentiable.mul ?_ ?_
  · refine Differentiable.fun_sum fun σ _ => Differentiable.const_mul ?_ _
    exact Differentiable.fun_finsetProd fun _ _ => (du _ _).div_const _
  · exact Differentiable.fun_finsetProd fun _ _ => (dv _ _).div_const _

theorem continuous_reading (r : ℕ) (S : Finset (Fin n)) : Continuous (reading r S) := by
  have e (i j : Bits n) : Continuous (fun A : Reg n => A i j) := (entry i j).continuous
  unfold reading signal
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,alt_apply,
    state_apply,matrixNormalizedChoi]
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
  · refine continuous_finsetSum _ fun _ _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun _ _ => (e _ _).div_const _
  · exact (continuous_finsetProd _ fun _ _ => (e _ _).div_const _).star

private theorem bound {H P : Reg n} (hH : IsSelfAdjoint H) (hP : IsSelfAdjoint P)
    (hPn : ‖P‖≤1) {t T : ℝ} (ht : |t| ≤ T) (z : ℂ) :
    ‖prop H P t z‖ ≤ Real.exp (T*‖z‖) := by
  letI : CStarAlgebra (Reg n) := {}
  letI : NormedAlgebra ℚ (Reg n) := .restrictScalars ℚ ℂ _
  refine (norm_complex_field_evolution H P hH hP z t).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_of_le_one_right (by positivity) hPn).trans
    (mul_le_mul ht (Complex.abs_im_le_norm z) (abs_nonneg _) ((abs_nonneg _).trans ht))

def detector (r : ℕ) (S : Finset (Fin n)) {m : ℕ} (H : Reg n)
    (P : Fin m → Reg n) (t : ℝ) (x : Fin m → ℝ) :=
  reading r S (unitaryEvolution (affineHamiltonian H P x) t)

theorem continuous_detector (r : ℕ) (S : Finset (Fin n)) {m : ℕ} (H : Reg n)
    (P : Fin m → Reg n) (t : ℝ) : Continuous (detector r S H P t) := by
  letI : CStarAlgebra (Reg n) := {}
  letI : NormedAlgebra ℚ (Reg n) := .restrictScalars ℚ ℂ _
  have flow : Continuous (fun K : Reg n => unitaryEvolution K t) :=
    NormedSpace.exp_continuous.comp ((continuous_id.const_smul (-Complex.I)).const_smul t)
  exact (continuous_reading r S).comp (flow.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ => (Complex.continuous_ofReal.comp
      (continuous_apply i)).smul continuous_const)))

def growth (r : ℕ) (T q : ℝ) := (Real.exp (T*q))^r * (price r*(Real.exp (T*q))^r)

private theorem entire_detector (r : ℕ) (S : Finset (Fin n)) {m : ℕ}
    (H : Reg n) (P : Fin m → Reg n)
    (hH : IsSelfAdjoint H) (hP : ∀ i, IsSelfAdjoint (P i)) (hPn : ∀ i, ‖P i‖ ≤ 1)
    {t T : ℝ} (ht : |t| ≤ T) :
    ∀ i, EntireFieldSlice (detector r S H P t) (growth r T) i := by
  intro i x
  let R := H+∑ j∈Finset.univ.erase i, (x j:ℂ) • P j
  have hR : IsSelfAdjoint R := by
    change star R=R
    unfold R
    simp only [star_add,star_sum,star_smul,hH.star_eq,fun j => (hP j).star_eq,
      Complex.star_def,Complex.conj_ofReal]
  let U := prop R (P i)
  have hu (s : ℝ) : Differentiable ℂ (U s) :=
    fun z => (prop_analytic R (P i) s z).differentiableAt
  refine ⟨_,holomorphic r S _ _ (hu t) (hu (-t)),fun s => ?_,fun z => ?_⟩
  · unfold detector reading
    rw [shiftField,signal_real]
    change inner ℂ (state r (star (prop R (P i) (-t) ↑s))) _=_
    rw [prop_star _ _ hR (hP i),neg_neg]
    rfl
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_
      (norm_nonneg _) (by positivity))
    · refine (state_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      rw [norm_star]
      exact bound hR (hP i) (hPn i) (by rwa [abs_neg]) z
    · refine (alt_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (price_pos _).le)
      exact (state_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (bound hR (hP i) (hPn i) ht z) _)

/-- Calibrating a fixed set of couplings gives a common threshold at
all chain lengths, without any size condition on the frozen terms. -/
theorem gaussian_detector (r m : ℕ) {a h η T : ℝ} (hh : 0<h) (hη : 0<η) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (S : Finset (Fin n)) (H : Reg n) (P : Fin m → Reg n),
      IsSelfAdjoint H → (∀ i, IsSelfAdjoint (P i)) → (∀ i, ‖P i‖≤1) →
      ∀ t : ℝ, |t|≤T → ∀ u : Fin m → ℝ, (∀ i, |u i|≤a) →
      h≤|detector r S H P t u| →
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1))
        {x | |detector r S H P t x|≤c} ≤ ENNReal.ofReal η := by
  obtain ⟨c,hc,hg⟩ := gaussian_fields_signal (a:=a) m hh hη (growth r T)
    (fun _ => by unfold growth; have := price_pos r; positivity)
  exact ⟨c,hc,fun _ S H P hH hP hPn _ ht =>
    hg _ (continuous_detector r S H P _) (entire_detector r S H P hH hP hPn ht)⟩

#print axioms gaussian_detector

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
