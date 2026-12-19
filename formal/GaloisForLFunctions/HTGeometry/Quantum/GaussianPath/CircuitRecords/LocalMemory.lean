import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Dephasing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.CommutatorCertificate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.SpinRelations
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.MajoranaChain
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw
import GaloisForLFunctions.HTGeometry.PolynomialHermitianSpectrumGenericity
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import GaloisForLFunctions.HTGeometry.ReplicaHilbertCoareaIncidenceLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.Autocorrelation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Occupation
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion

/-!
# Local memory forces linear gate complexity on every Heisenberg-time record

The memory of a site at date t is ∑_a tr(σ^a_v U_t σ^a_v U_t^*)/D, summed over the three Pauli
axes. A circuit with s two-qubit gates touches at most 2s sites. Each untouched site commutes
with the evolution up to 2ε, so its memory is at least 3(1 - 2ε), and every memory is at least
-3. If every date of a record has an s-gate fit, the total memory averaged over the record is at
least 3(1 - 2ε)(K - 2s) - 6s.

In the energy eigenbasis the record average of the memory of (v, a) is the diagonal weight
∑_i |⟨i|σ^a_v|i⟩|²/D, up to the paired discrepancy of the dephasing estimate, which is at most
weighted/(DT). For a simple spectrum, the three diagonal weights of one site add up to the mean
squared Bloch vector of the eigenstates, at most one. So the total long-time memory is at most
K, a purity bound that holds for every Hamiltonian.

Hence 3(1 - 2ε)(K - 2s) - 6s > K + 3K weighted/(DT) forces a date in the record with no s-gate
fit. On the Gaussian chain, weighted < D² √N K², so with s ≤ K/8 and ε ≤ 1/40 every record of
length 8 D √N K² contains a date at which every fit needs more than K/8 gates. No statistics of
levels or gaps, and no transport, enter.
-/

open Finset Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
open Dephasing.PairedFields Dephasing.PairedFields.Repulsion UntouchedSites
open private visit_measurable from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Occupation
noncomputable section

variable {n : ℕ}

/-- The coefficient vector of a single label. -/
def unitField (l : PathLabel n) : Coeff n := Pi.single l 1

theorem power_unitField (l : PathLabel n) : power (unitField l) = 1 := by
  unfold power unitField
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem generator_unitField (l : PathLabel n) :
    (generator (unitField l)).val = finitePauliMatrix (pathWord l) := by
  change pathHamiltonian (WithLp.toLp 2 (unitField l)) = _
  rw [pathHamiltonian_eq_sum, Finset.sum_eq_single l]
  · simp [unitField]
  · intro b _ hb
    simp [unitField, hb]
  · simp

/-- The onsite label (v, a) carries the Pauli σ^a at site v. -/
theorem pathWord_onsite (v : Fin (n+2)) (a : Fin 3) :
    finitePauliMatrix (pathWord (Sum.inl (v, a) : PathLabel n)) = spin v a := rfl

/-- The (unnormalized) memory of the Pauli at label l after time t. -/
def memory (x : Coeff n) (l : PathLabel n) (t : ℝ) : ℂ :=
  Matrix.trace (finitePauliMatrix (pathWord l) *
    (unitaryEvolution (generator x).val t * finitePauliMatrix (pathWord l) *
      star (unitaryEvolution (generator x).val t)))

private theorem norm_trace_le {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    ‖Matrix.trace M‖ ≤ Fintype.card I * ‖M‖ := by
  calc ‖Matrix.trace M‖ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖M‖ := Finset.sum_le_sum fun i _ => norm_entry_le_l2_opNorm M i i
    _ = Fintype.card I * ‖M‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]


/-- **Purity of one site.** For a unit vector and three Hermitian involutions that pairwise
anticommute, the squared expectations add up to at most one: the Bloch vector of the reduced
state has length at most one. -/
private theorem bloch_le_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Fin 3 → Matrix I I ℂ) (hH : ∀ a, (σ a)ᴴ = σ a) (hsq : ∀ a, σ a * σ a = 1)
    (hanti : ∀ a b, a ≠ b → σ a * σ b = -(σ b * σ a)) (w : I → ℂ)
    (hw : ‖WithLp.toLp 2 w‖ = 1) :
    ∑ a, ‖star w ⬝ᵥ (σ a *ᵥ w)‖^2 ≤ 1 := by
  set c : Fin 3 → ℂ := fun a => star w ⬝ᵥ (σ a *ᵥ w) with hcdef
  have hreal (a : Fin 3) : star (c a) = c a := by
    simp only [hcdef]
    rw [← star_dotProduct, Matrix.star_mulVec, hH a, ← Matrix.dotProduct_mulVec]
  set M : Matrix I I ℂ := ∑ a, c a • σ a with hM
  have hMM : M * M = (∑ a, c a * c a) • (1 : Matrix I I ℂ) := by
    simp only [hM, Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul, hsq]
    rw [hanti 1 0 (by decide), hanti 2 0 (by decide), hanti 2 1 (by decide)]
    simp only [smul_neg, add_smul]
    rw [mul_comm (c 1) (c 0), mul_comm (c 2) (c 0), mul_comm (c 2) (c 1)]
    abel
  have hstar : star M = M := by
    simp only [hM, star_sum, star_smul, hreal]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.star_eq_conjTranspose, hH a]
  have hexp : star w ⬝ᵥ (M *ᵥ w) = ∑ a, c a * c a := by
    simp only [hM, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    rfl
  have hcc (a : Fin 3) : c a * c a = (‖c a‖ : ℂ)^2 := by
    have h1 : c a * c a = star (c a) * c a := by rw [hreal a]
    rw [h1, Complex.star_def, Complex.conj_mul']
  set r : ℝ := ∑ a, ‖c a‖^2 with hr
  have hsum : ∑ a, c a * c a = (r : ℂ) := by
    rw [hr]; push_cast; exact Finset.sum_congr rfl fun a _ => hcc a
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- ‖M‖² = r by the C*-identity
  have hnormsq : ‖M‖ * ‖M‖ = r := by
    rw [← CStarRing.norm_star_mul_self, hstar, hMM, hsum, norm_smul, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  -- r = ⟨w|M|w⟩ ≤ ‖M‖
  have hle : r ≤ ‖M‖ := by
    have he : star w ⬝ᵥ (M *ᵥ w) = inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (M *ᵥ w)) := by
      rw [inner_toLp_eq_finiteComplexInner]
      unfold finiteComplexInner dotProduct
      simp only [Pi.star_apply, RCLike.star_def]
    have hm := M.l2_opNorm_mulVec (WithLp.toLp 2 w)
    change ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ at hm
    have h1 : ‖star w ⬝ᵥ (M *ᵥ w)‖ ≤ ‖M‖ := by
      rw [he]
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [hw, one_mul]
      simpa [hw] using hm
    rw [hexp, hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at h1
    exact h1
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg _
  nlinarith


private theorem unitary_conj {V : MatPath n} (hV : V ∈ unitary (MatPath n)) : V * Vᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem hV

/-- The memory in the energy eigenbasis. -/
theorem memory_eq_sum (x : Coeff n) (l : PathLabel n) (t : ℝ) :
    memory x l t = ∑ i, ∑ j, star (perturbation x (unitField l) i j) *
      evolved x (unitField l) t i j := by
  set V : MatPath n := ((generator x).2.isHermitian.eigenvectorUnitary : MatPath n) with hVdef
  have hV : V * Vᴴ = 1 := unitary_conj (generator x).2.isHermitian.eigenvectorUnitary.2
  set P := finitePauliMatrix (pathWord l) with hPdef
  set U := unitaryEvolution (generator x).val t with hUdef
  have hp : perturbation x (unitField l) = Vᴴ * P * V := by
    unfold perturbation frame
    rw [generator_unitField]
  have he : evolved x (unitField l) t = Vᴴ * (U * P * star U) * V := by
    unfold evolved frame
    rw [generator_unitField]
  have hherm : (Vᴴ * P * V)ᴴ = Vᴴ * P * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (finitePauliMatrix_isHermitian (pathWord l)).eq, Matrix.mul_assoc]
  have htr : memory x l t = Matrix.trace ((Vᴴ * P * V) * (Vᴴ * (U * P * star U) * V)) := by
    have hm : (Vᴴ * P * V) * (Vᴴ * (U * P * star U) * V) = Vᴴ * (P * (U * P * star U) * V) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul]
    rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V,
      hV, Matrix.mul_one]
    show Matrix.trace (P * (U * P * star U)) = _
    simp only [Matrix.mul_assoc]
  rw [htr, ← hp, ← he]
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [hp]
  conv_lhs => rw [← hherm]
  rw [Matrix.conjTranspose_apply]

/-- The record integral of the memory: the long-time diagonal term plus the paired
discrepancy of the dephasing estimate. -/
theorem integral_memory (x : Coeff n) (l : PathLabel n) (a T : ℝ) (hT : 0 < T) :
    (∫ t in a..a+T, memory x l t) =
      (T:ℂ) * (∑ i, ∑ j, star (perturbation x (unitField l) i j) *
        discrepancy x (unitField l) a T i j) +
      (T:ℂ) * (∑ i, ∑ j, star (perturbation x (unitField l) i j) *
        (if energies x i = energies x j then perturbation x (unitField l) i j else 0)) ∧
    Continuous (memory x l) := by
  set y := unitField l
  have hT0 : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hcev (i j : Index n) : Continuous fun t => evolved x y t i j := by
    have he : (fun t => evolved x y t i j) = fun t : ℝ => perturbation x y i j *
        Complex.exp (Complex.I * (((energies x j - energies x i : ℝ) : ℂ) * (t : ℂ))) :=
      funext fun t => motion x y i j t
    rw [he]
    fun_prop
  have hcf (i j : Index n) : Continuous fun t => star (perturbation x y i j) * evolved x y t i j :=
    continuous_const.mul (hcev i j)
  have hform : memory x l = fun t => ∑ i, ∑ j, star (perturbation x y i j) * evolved x y t i j :=
    funext fun t => memory_eq_sum x l t
  refine ⟨?_, ?_⟩
  · rw [hform]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hcf i j).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_finsetSum fun j _ => (hcf _ j).intervalIntegrable _ _]
    have hterm (i j : Index n) : (∫ t in a..a+T, star (perturbation x y i j) * evolved x y t i j) =
        (T:ℂ) * (star (perturbation x y i j) * discrepancy x y a T i j) +
          (T:ℂ) * (star (perturbation x y i j) *
            (if energies x i = energies x j then perturbation x y i j else 0)) := by
      rw [intervalIntegral.integral_const_mul]
      have hr : (∫ t in a..a+T, evolved x y t i j) = remainder x y a T i j +
          if energies x i = energies x j then (T:ℂ)*perturbation x y i j else 0 := by
        unfold remainder
        ring
      have hd : remainder x y a T i j = (T:ℂ) * discrepancy x y a T i j := by
        unfold discrepancy
        rw [mul_div_cancel₀ _ hT0]
      rw [hr, hd]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  · rw [hform]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hcf i j

/-- For a simple spectrum the long-time term is the sum of squared diagonal entries. -/
private theorem diag_sum (x : Coeff n) (hinj : Function.Injective (energies x)) (p : MatPath n) :
    ∑ i, ∑ j, star (p i j) * (if energies x i = energies x j then p i j else 0) =
      ∑ i, ((‖p i i‖^2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [if_neg (fun h => hj (hinj h).symm), mul_zero]) (by simp)]
  rw [if_pos rfl, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- Diagonal entries of a frame Pauli are expectations in the eigenvectors, and the three axes
of one site have squared diagonal entries adding up to at most one. -/
private theorem site_diag_le_one (x : Coeff n) (v : Fin (n+2)) (i : Index n) :
    ∑ a : Fin 3, ‖perturbation x (unitField (Sum.inl (v, a))) i i‖^2 ≤ 1 := by
  set V : MatPath n := ((generator x).2.isHermitian.eigenvectorUnitary : MatPath n) with hVdef
  have hVu : V ∈ unitary (MatPath n) := (generator x).2.isHermitian.eigenvectorUnitary.2
  let w : Index n → ℂ := fun y => V y i
  have hw' : w = V *ᵥ Pi.single i 1 := by
    ext y
    simp [w]
  have hw : ‖WithLp.toLp 2 w‖ = 1 := by
    let Φ := Matrix.toEuclideanCLM (n := Index n) (𝕜 := ℂ)
    rw [hw', show WithLp.toLp 2 (V *ᵥ Pi.single i 1) = (Φ V) (WithLp.toLp 2 (Pi.single i 1)) from
      (Matrix.toEuclideanCLM_toLp V _).symm,
      norm_apply_of_mem_unitary (Unitary.map_mem Φ hVu)]
    simp
  have hent (a : Fin 3) : perturbation x (unitField (Sum.inl (v, a))) i i =
      star w ⬝ᵥ (spin v a *ᵥ w) := by
    unfold perturbation frame
    rw [generator_unitField, pathWord_onsite]
    change (Vᴴ * spin v a * V) i i = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, w, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  simp_rw [hent]
  exact bloch_le_one (fun a => spin v a) (fun a => (finitePauliMatrix_isHermitian _).eq)
    (fun a => spin_sq v a) (fun a b hab => ShallowTargets.spin_anti v hab) w hw


/-- Every memory is at least -D, and a Pauli that commutes with the evolution up to 2ε keeps
memory at least D(1 - 2ε). -/
private theorem memory_re_bounds (x : Coeff n) (v : Fin (n+2)) (b : Fin 3) (t ε : ℝ) :
    -(Fintype.card (Index n) : ℝ) ≤ (memory x (Sum.inl (v, b)) t).re ∧
      (‖unitaryEvolution (generator x).val t * spin v b -
          spin v b * unitaryEvolution (generator x).val t‖ ≤ 2*ε →
        (Fintype.card (Index n) : ℝ) * (1 - 2*ε) ≤ (memory x (Sum.inl (v, b)) t).re) := by
  set U := unitaryEvolution (generator x).val t with hUdef
  set σ := spin v b with hσdef
  have hU := unitaryEvolution_mem_unitary (generator x).2 t
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hσ : ‖σ‖ = 1 := norm_finitePauliMatrix _
  have hUn : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have hsU : ‖star U‖ = 1 := by rw [norm_star, hUn]
  have hmem : memory x (Sum.inl (v, b)) t = Matrix.trace (σ * (U * σ * star U)) := rfl
  have hD : (0:ℝ) ≤ Fintype.card (Index n) := Nat.cast_nonneg _
  constructor
  · have hn : ‖σ * (U * σ * star U)‖ ≤ 1 := by
      have e1 := norm_mul_le σ (U * σ * star U)
      have e2 := norm_mul_le (U * σ) (star U)
      have e3 := norm_mul_le U σ
      rw [hσ, one_mul] at e1
      rw [hsU, mul_one] at e2
      rw [hUn, hσ, one_mul] at e3
      linarith
    have h1 := (norm_trace_le (σ * (U * σ * star U))).trans
      (mul_le_mul_of_nonneg_left hn hD)
    have h2 := Complex.abs_re_le_norm (Matrix.trace (σ * (U * σ * star U)))
    rw [hmem]
    have := neg_abs_le (Matrix.trace (σ * (U * σ * star U))).re
    linarith
  · intro hc
    set E := U * σ - σ * U with hE
    have hUσ : U * σ = σ * U + E := by rw [hE]; abel
    have key : σ * (U * σ * star U) = 1 + σ * E * star U := by
      calc σ * (U * σ * star U) = σ * ((σ * U + E) * star U) := by rw [hUσ]
        _ = (σ * σ) * (U * star U) + σ * E * star U := by noncomm_ring
        _ = 1 + σ * E * star U := by rw [hσdef, spin_sq, hUU, one_mul]
    have hn : ‖σ * E * star U‖ ≤ 2*ε := by
      have e1 := norm_mul_le (σ * E) (star U)
      have e2 := norm_mul_le σ E
      rw [hsU, mul_one] at e1
      rw [hσ, one_mul] at e2
      linarith
    have h1 := (norm_trace_le (σ * E * star U)).trans (mul_le_mul_of_nonneg_left hn hD)
    have h2 := Complex.abs_re_le_norm (Matrix.trace (σ * E * star U))
    have h3 := neg_abs_le (Matrix.trace (σ * E * star U)).re
    rw [hmem, key, Matrix.trace_add, Matrix.trace_one, Complex.add_re, Complex.natCast_re]
    linarith

/-- **Local memory forces gate complexity, for any couplings with simple spectrum.** If
K D + 3K weighted/T < 3D(1 - 2ε)(K - 2s) - 6Ds, then every record [a, a + T] contains a date at
which no circuit of s two-qubit gates is within ε of the evolution. -/
theorem memory_onset (x : Coeff n) (hinj : Function.Injective (energies x)) {s : ℕ} {ε a T : ℝ}
    (hε : ε ≤ 1) (hT : 0 < T)
    (hgap : ((n+2:ℕ):ℝ) * (Fintype.card (Index n) : ℝ) + 3*((n+2:ℕ):ℝ) * weighted x / T <
      3*(Fintype.card (Index n) : ℝ)*(1-2*ε)*(((n+2:ℕ):ℝ) - 2*s) -
        6*(Fintype.card (Index n) : ℝ)*s) :
    ∃ t ∈ Icc a (a+T), ¬ HasProjectiveCircuitApproximation (n+2) ε s
      (unitaryEvolution (generator x).val t) := by
  by_contra hno
  push Not at hno
  set D : ℝ := (Fintype.card (Index n) : ℝ) with hDdef
  set Kr : ℝ := ((n+2:ℕ):ℝ) with hKr
  have hD : 0 ≤ D := Nat.cast_nonneg _
  let F : ℝ → ℂ := fun t => ∑ v : Fin (n+2), ∑ b : Fin 3, memory x (Sum.inl (v, b)) t
  have hcF : Continuous F := continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun b _ => (integral_memory x (Sum.inl (v, b)) a T hT).2
  -- every date of the record has an s-gate fit, hence large memory
  have hlow : ∀ t ∈ Icc a (a+T), 3*D*(1-2*ε)*(Kr - 2*s) - 6*D*s ≤ (F t).re := by
    intro t ht
    obtain ⟨S, hS, hc⟩ := UntouchedSites.LocalReturns.commutator_le_of_approximation (hno t ht)
    have hsplit : (F t).re = ∑ v ∈ S, ∑ b : Fin 3, (memory x (Sum.inl (v, b)) t).re +
        ∑ v ∈ Sᶜ, ∑ b : Fin 3, (memory x (Sum.inl (v, b)) t).re := by
      simp only [F, Complex.re_sum]
      rw [Finset.sum_add_sum_compl]
    have hin : ∑ v ∈ S, (-(3*D)) ≤ ∑ v ∈ S, ∑ b : Fin 3, (memory x (Sum.inl (v, b)) t).re :=
      Finset.sum_le_sum fun v _ => by
        rw [Fin.sum_univ_three]
        have h0 := (memory_re_bounds x v 0 t ε).1
        have h1 := (memory_re_bounds x v 1 t ε).1
        have h2 := (memory_re_bounds x v 2 t ε).1
        linarith
    have hout : ∑ v ∈ Sᶜ, 3*D*(1-2*ε) ≤ ∑ v ∈ Sᶜ, ∑ b : Fin 3, (memory x (Sum.inl (v, b)) t).re :=
      Finset.sum_le_sum fun v hv => by
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        rw [Fin.sum_univ_three]
        have h0 := (memory_re_bounds x v 0 t ε).2 (hc v hv' 0)
        have h1 := (memory_re_bounds x v 1 t ε).2 (hc v hv' 1)
        have h2 := (memory_re_bounds x v 2 t ε).2 (hc v hv' 2)
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hin hout
    have hcard : ((Sᶜ).card : ℝ) = Kr - S.card := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (S.card_le_univ.trans_eq
        (Fintype.card_fin _))]
    rw [hcard] at hout
    have hS' : (S.card : ℝ) ≤ 2*s := by exact_mod_cast hS
    have hε' : 0 ≤ 3*D*(1-2*ε) + 3*D := by nlinarith
    rw [hsplit]
    nlinarith
  have hab : a ≤ a+T := by linarith
  -- the record integral is bounded below by the date-wise bound
  have hre_int : (∫ t in a..a+T, F t).re = ∫ t in a..a+T, (F t).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (hcF.intervalIntegrable (μ := volume) a (a+T))
    simpa using h.symm
  have hlowI : T * (3*D*(1-2*ε)*(Kr - 2*s) - 6*D*s) ≤ (∫ t in a..a+T, F t).re := by
    rw [hre_int]
    have h := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
      ((Complex.continuous_re.comp hcF).intervalIntegrable _ _) hlow
    rwa [intervalIntegral.integral_const, smul_eq_mul, show a+T-a = T by ring] at h
  -- and bounded above by the long-time memory, at most one per site, plus the discrepancy
  have hint : (∫ t in a..a+T, F t) = ∑ v : Fin (n+2), ∑ b : Fin 3,
      ((T:ℂ) * (∑ i, ∑ j, star (perturbation x (unitField (Sum.inl (v, b))) i j) *
          discrepancy x (unitField (Sum.inl (v, b))) a T i j) +
        (T:ℂ) * (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ))) := by
    simp only [F]
    rw [intervalIntegral.integral_finsetSum fun v _ => (continuous_finsetSum _ fun b _ =>
      (integral_memory x (Sum.inl (v, b)) a T hT).2).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ =>
      ((integral_memory x (Sum.inl (v, b)) a T hT).2).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(integral_memory x (Sum.inl (v, b)) a T hT).1, diag_sum x hinj]
  have hdisc (l : PathLabel n) : (∑ i, ∑ j, star (perturbation x (unitField l) i j) *
      discrepancy x (unitField l) a T i j).re ≤ weighted x / T := by
    have hp := pairing x (unitField l) a T hT
    rw [power_unitField, one_mul] at hp
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _) (le_trans ?_ hp)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_star, mul_comm]
  have hdiag (v : Fin (n+2)) : ∑ b : Fin 3,
      (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ)).re ≤ D := by
    simp only [Complex.re_sum, Complex.ofReal_re]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ b : Fin 3, ‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2
        ≤ ∑ _i : Index n, (1:ℝ) := Finset.sum_le_sum fun i _ => site_diag_le_one x v i
      _ = D := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hup : (∫ t in a..a+T, F t).re ≤ 3*Kr*weighted x + T*(Kr*D) := by
    rw [hint, Complex.re_sum]
    have hv (v : Fin (n+2)) : (∑ b : Fin 3, ((T:ℂ) * (∑ i, ∑ j,
        star (perturbation x (unitField (Sum.inl (v, b))) i j) *
          discrepancy x (unitField (Sum.inl (v, b))) a T i j) +
        (T:ℂ) * (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ)))).re ≤
          3*weighted x + T*D := by
      rw [Complex.re_sum]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ b : Fin 3, (∑ i, ∑ j, star (perturbation x (unitField (Sum.inl (v, b))) i j) *
          discrepancy x (unitField (Sum.inl (v, b))) a T i j).re ≤ 3*(weighted x / T) := by
        rw [Fin.sum_univ_three]
        have := hdisc (Sum.inl (v, 0)); have := hdisc (Sum.inl (v, 1)); have := hdisc (Sum.inl (v, 2))
        linarith
      have h2 := hdiag v
      have h3 : T * (3*(weighted x / T)) = 3*weighted x := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hT.le, mul_le_mul_of_nonneg_left h2 hT.le]
    calc ∑ v : Fin (n+2), _ ≤ ∑ _v : Fin (n+2), (3*weighted x + T*D) := Finset.sum_le_sum fun v _ => hv v
      _ = 3*Kr*weighted x + T*(Kr*D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKr]
        push_cast
        ring
  have hg := mul_lt_mul_of_pos_left hgap hT
  have hTw : T * (Kr * D + 3*Kr*weighted x/T) = T*(Kr*D) + 3*Kr*weighted x := by field_simp
  rw [hTw] at hg
  linarith

#print axioms memory_onset

/-- The record integral of the total memory is at most 3K weighted + T K D: the long-time memory is
at most one per site and the paired discrepancy of each onsite field at most weighted/T. -/
private theorem memory_record_upper (x : Coeff n) (hinj : Function.Injective (energies x))
    (a T : ℝ) (hT : 0 < T) :
    (∫ t in a..a+T, ∑ v : Fin (n+2), ∑ b : Fin 3, memory x (Sum.inl (v, b)) t).re ≤
      3*((n+2:ℕ):ℝ)*weighted x + T*(((n+2:ℕ):ℝ)*(Fintype.card (Index n) : ℝ)) := by
  set D : ℝ := (Fintype.card (Index n) : ℝ) with hDdef
  set Kr : ℝ := ((n+2:ℕ):ℝ) with hKr
  have hint : (∫ t in a..a+T, ∑ v : Fin (n+2), ∑ b : Fin 3, memory x (Sum.inl (v, b)) t) =
      ∑ v : Fin (n+2), ∑ b : Fin 3,
      ((T:ℂ) * (∑ i, ∑ j, star (perturbation x (unitField (Sum.inl (v, b))) i j) *
          discrepancy x (unitField (Sum.inl (v, b))) a T i j) +
        (T:ℂ) * (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ))) := by
    rw [intervalIntegral.integral_finsetSum fun v _ => (continuous_finsetSum _ fun b _ =>
      (integral_memory x (Sum.inl (v, b)) a T hT).2).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ =>
      ((integral_memory x (Sum.inl (v, b)) a T hT).2).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(integral_memory x (Sum.inl (v, b)) a T hT).1, diag_sum x hinj]
  have hdisc (l : PathLabel n) : (∑ i, ∑ j, star (perturbation x (unitField l) i j) *
      discrepancy x (unitField l) a T i j).re ≤ weighted x / T := by
    have hp := pairing x (unitField l) a T hT
    rw [power_unitField, one_mul] at hp
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _) (le_trans ?_ hp)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_star, mul_comm]
  have hdiag (v : Fin (n+2)) : ∑ b : Fin 3,
      (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ)).re ≤ D := by
    simp only [Complex.re_sum, Complex.ofReal_re]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ b : Fin 3, ‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2
        ≤ ∑ _i : Index n, (1:ℝ) := Finset.sum_le_sum fun i _ => site_diag_le_one x v i
      _ = D := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hint, Complex.re_sum]
  have hv (v : Fin (n+2)) : (∑ b : Fin 3, ((T:ℂ) * (∑ i, ∑ j,
      star (perturbation x (unitField (Sum.inl (v, b))) i j) *
        discrepancy x (unitField (Sum.inl (v, b))) a T i j) +
      (T:ℂ) * (∑ i, ((‖perturbation x (unitField (Sum.inl (v, b))) i i‖^2 : ℝ) : ℂ)))).re ≤
        3*weighted x + T*D := by
    rw [Complex.re_sum]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ b : Fin 3, (∑ i, ∑ j, star (perturbation x (unitField (Sum.inl (v, b))) i j) *
        discrepancy x (unitField (Sum.inl (v, b))) a T i j).re ≤ 3*(weighted x / T) := by
      rw [Fin.sum_univ_three]
      have := hdisc (Sum.inl (v, 0)); have := hdisc (Sum.inl (v, 1)); have := hdisc (Sum.inl (v, 2))
      linarith
    have h2 := hdiag v
    have h3 : T * (3*(weighted x / T)) = 3*weighted x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hT.le, mul_le_mul_of_nonneg_left h2 hT.le]
  calc ∑ v : Fin (n+2), _ ≤ ∑ _v : Fin (n+2), (3*weighted x + T*D) :=
        Finset.sum_le_sum fun v _ => hv v
    _ = 3*Kr*weighted x + T*(Kr*D) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKr]
      push_cast
      ring

/-- The total memory is D (3K - overlap deficit of U_t^*), with the corpus overlap deficit. -/
private theorem memory_total_eq (x : Coeff n) (t : ℝ) :
    (∑ v : Fin (n+2), ∑ b : Fin 3, memory x (Sum.inl (v, b)) t).re =
      (Fintype.card (Index n) : ℝ) * (3*((n+2:ℕ):ℝ) -
        LocalReturns.overlapDeficit (star (unitaryEvolution (generator x).val t))) := by
  set U := unitaryEvolution (generator x).val t
  have hD : (Fintype.card (Index n) : ℝ) ≠ 0 := by positivity
  have h (v : Fin (n+2)) (b : Fin 3) : (memory x (Sum.inl (v, b)) t).re =
      (Fintype.card (Index n) : ℝ) * LocalReturns.returnOverlap (star U) (spin v b) := by
    unfold LocalReturns.returnOverlap memory
    rw [star_star, pathWord_onsite, Matrix.trace_mul_comm (spin v b)]
    field_simp
    simp only [Matrix.mul_assoc]
  simp only [Complex.re_sum, h, LocalReturns.overlapDeficit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- star U_t is U_{-t}. -/
private theorem star_evolution (x : Coeff n) (t : ℝ) :
    star (unitaryEvolution (generator x).val t) = unitaryEvolution (generator x).val (-t) := by
  have hU := unitaryEvolution_mem_unitary (generator x).2 t
  have hprod : unitaryEvolution (generator x).val (-t) * unitaryEvolution (generator x).val t = 1 := by
    simpa only [zero_sub, unitaryEvolution, zero_smul, NormedSpace.exp_zero] using
      unitaryEvolution_sub_mul (generator x) 0 t
  calc star (unitaryEvolution (generator x).val t)
      = (unitaryEvolution (generator x).val (-t) * unitaryEvolution (generator x).val t) *
          star (unitaryEvolution (generator x).val t) := by rw [hprod, one_mul]
    _ = unitaryEvolution (generator x).val (-t) := by
      rw [mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]

/-- **Local memory bounds the time spent at low complexity, for any couplings with simple
spectrum.** Let G be the set of dates of (a, a + T] at which some circuit of s gates is within ε
of the evolution. Then (4K - 8s - 4ε²K) D |G| ≤ 2KDT + 3K weighted. -/
theorem memory_fraction (x : Coeff n) (hinj : Function.Injective (energies x)) (s : ℕ)
    {ε a T : ℝ} (hT : 0 < T) :
    (4*((n+2:ℕ):ℝ) - 8*s - 4*ε^2*((n+2:ℕ):ℝ)) * (Fintype.card (Index n) : ℝ) *
        volume.real (SharpOccupation.visitSet (generator x) s ε ∩ Ioc a (a+T)) ≤
      2*((n+2:ℕ):ℝ)*(Fintype.card (Index n) : ℝ)*T + 3*((n+2:ℕ):ℝ)*weighted x := by
  set D : ℝ := (Fintype.card (Index n) : ℝ) with hDdef
  set Kr : ℝ := ((n+2:ℕ):ℝ) with hKr
  set G := SharpOccupation.visitSet (generator x) s ε ∩ Ioc a (a+T) with hG
  have hD : 0 < D := by positivity
  have hGm : MeasurableSet G := (visit_measurable (generator x) s ε).inter measurableSet_Ioc
  let F : ℝ → ℂ := fun t => ∑ v : Fin (n+2), ∑ b : Fin 3, memory x (Sum.inl (v, b)) t
  have hcF : Continuous F := continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun b _ => (integral_memory x (Sum.inl (v, b)) a T hT).2
  -- the overlap deficit is at most 4K, and at most 8s + 4ε²K at a fit
  have hdef_le (t : ℝ) : LocalReturns.overlapDeficit (star (unitaryEvolution (generator x).val t)) ≤
      4*Kr := by
    have hU : star (unitaryEvolution (generator x).val t) ∈ unitary (SpinMatrix (Fin (n+2))) :=
      Unitary.star_mem (unitaryEvolution_mem_unitary (generator x).2 t)
    rw [ErrorLaw.overlapDeficit_eq_size hU]
    have hone := ErrorLaw.sum_normSq_pauliCoeff_unitary hU
    have hle : ∑ W, ((LocalReturns.labelSupport W).card:ℝ) *
        ‖ErrorLaw.pauliCoeff (star (unitaryEvolution (generator x).val t)) W‖^2 ≤
        ∑ W, Kr * ‖ErrorLaw.pauliCoeff (star (unitaryEvolution (generator x).val t)) W‖^2 :=
      Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_right (by
        rw [hKr]; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
        (sq_nonneg _)
    rw [← Finset.mul_sum, hone, mul_one] at hle
    linarith
  have hpt (t : ℝ) : -(Kr*D) + (4*Kr - 8*s - 4*ε^2*Kr)*D * G.indicator (fun _ => (1:ℝ)) t ≤
      (F t).re := by
    have he := memory_total_eq x t
    by_cases ht : t ∈ G
    · rw [Set.indicator_of_mem ht, mul_one]
      have hfit : HasProjectiveCircuitApproximation (n+2) ε s
          (star (unitaryEvolution (generator x).val t)) := by
        rw [star_evolution]
        exact HasProjectiveCircuitApproximation.neg_time (generator x) ht.1
      have hU : star (unitaryEvolution (generator x).val t) ∈ unitary (SpinMatrix (Fin (n+2))) :=
        Unitary.star_mem (unitaryEvolution_mem_unitary (generator x).2 t)
      have hd := ErrorLaw.overlapDeficit_le_of_approximation hU hfit
      simp only [F]
      rw [he]
      push_cast at hd
      nlinarith
    · rw [Set.indicator_of_notMem ht, mul_zero, add_zero]
      simp only [F]
      rw [he]
      nlinarith [hdef_le t]
  have hab : a ≤ a+T := by linarith
  have hind : IntervalIntegrable (fun t => G.indicator (fun _ => (1:ℝ)) t) volume a (a+T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc a (a+T)) volume :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hone.indicator hGm
  have hre_int : (∫ t in a..a+T, F t).re = ∫ t in a..a+T, (F t).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (hcF.intervalIntegrable (μ := volume) a (a+T))
    simpa using h.symm
  have hlowI : -(Kr*D)*T + (4*Kr - 8*s - 4*ε^2*Kr)*D * volume.real G ≤ (∫ t in a..a+T, F t).re := by
    rw [hre_int]
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const.add (hind.const_mul _))
      ((Complex.continuous_re.comp hcF).intervalIntegrable _ _) (fun t _ => hpt t)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hind.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hab, integral_indicator hGm, setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one, measureReal_restrict_apply hGm, show a+T-a = T by ring] at h
    have hGI : G ∩ Ioc a (a+T) = G := Set.inter_eq_left.mpr inter_subset_right
    rw [hGI] at h
    linarith
  have hup := memory_record_upper x hinj a T hT
  linarith

#print axioms memory_fraction

/-- **Local memory on the Gaussian chain.** Almost surely, for all large chains, every record
[a, a + T] with K D + 3K cap/T < 3D(1 - 2ε)(K - 2s) - 6Ds contains a date at which no circuit of
s two-qubit gates is within ε of the evolution. -/
theorem gaussian_memory_onset :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ) (ε a T : ℝ), ε ≤ 1 → 0 < T →
      ((n+2:ℕ):ℝ) * (Fintype.card (Index n) : ℝ) + 3*((n+2:ℕ):ℝ) * cap n / T <
        3*(Fintype.card (Index n) : ℝ)*(1-2*ε)*(((n+2:ℕ):ℝ) - 2*s) -
          6*(Fintype.card (Index n) : ℝ)*s →
      ∃ t ∈ Icc a (a+T), ¬ HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) := by
  filter_upwards [gaussian_weighted, gaussian_path_all_prefixes_maximally_projective] with ω hw hmp
  filter_upwards [hw, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro s ε a T hε hT hgap
  have hinj : Function.Injective (energies (draw (k+1) ω)) := (hmp k).injective
  refine memory_onset (draw (k+1) ω) hinj hε hT (lt_of_le_of_lt ?_ hgap)
  have hK : (0:ℝ) ≤ ((k+1+2:ℕ):ℝ) := Nat.cast_nonneg _
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn.le (by positivity : (0:ℝ) ≤ 3*((k+1+2:ℕ):ℝ))) hT.le
  linarith

/-- **Linear complexity in every Heisenberg-time record.** Almost surely, for all large chains of
K sites, at every error ε ≤ 1/40 and every budget s ≤ K/8, every record of length at least
8 cap/2^K = 8 · 2^K √N K² contains a date at which no circuit of s two-qubit gates is within ε of
the evolution. -/
theorem gaussian_memory_linear :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ) (ε a T : ℝ), 0 ≤ ε → ε ≤ 1/40 →
      8*(s:ℝ) ≤ ((n+2:ℕ):ℝ) → 8*cap n/(2:ℝ)^(n+2) ≤ T →
      ∃ t ∈ Icc a (a+T), ¬ HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) := by
  filter_upwards [gaussian_memory_onset] with ω hω
  filter_upwards [hω] with n hn
  intro s ε a T hε0 hε hs hT
  have hD : (Fintype.card (Index n) : ℝ) = (2:ℝ)^(n+2) := by
    simp [Index, Fintype.card_bool, Fintype.card_fin]
  have hDp : (0:ℝ) < (2:ℝ)^(n+2) := by positivity
  have hcap := cap_pos n
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine hn s ε a T (by linarith) hT0 ?_
  rw [hD]
  set D : ℝ := (2:ℝ)^(n+2)
  set K : ℝ := ((n+2:ℕ):ℝ)
  have hK : 0 < K := by positivity
  have h1 : 3*K*cap n/T ≤ 3*K*D/8 := by
    rw [div_le_iff₀ hT0]
    have h8 : 8*cap n ≤ T*D := by rwa [div_le_iff₀ hDp] at hT
    nlinarith
  have h2 : (19/20:ℝ) ≤ 1 - 2*ε := by linarith
  have h3 : 0 ≤ K - 2*s := by linarith
  have h4 : 3*D*(19/20)*(K - 2*s) ≤ 3*D*(1-2*ε)*(K - 2*s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
  have h5 : D*s ≤ D*K/8 := by nlinarith
  have h6 : 0 < D*K := mul_pos hDp hK
  nlinarith

#print axioms gaussian_memory_linear

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
