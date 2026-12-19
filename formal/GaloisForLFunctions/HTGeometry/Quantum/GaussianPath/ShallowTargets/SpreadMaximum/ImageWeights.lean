import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.WindowMeans
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SubsystemParseval

/-!
# Long-time weights of Heisenberg images

For Hermitian H with eigenvectors V and energies E, and any matrix P, the
Pauli coefficient of U_t P U_t^* on a word W is the exponential sum

  c_W(U_t P U_t^*) = 2^{-N} ∑_{j,k} W̃_{kj} P̃_{jk} e^{-i(E_j - E_k)t},   M̃ = V^* M V.

With non-degenerate gaps its long-time mean square is the off-diagonal
amplitudes in square plus the diagonal coherently. Summed over the words
inside A, the first part is at most 2^{|A|-N} for unitary P, by the mixed
subsystem Parseval bound ∑_{W ⊆ A} |⟨u, W v⟩|² ≤ 2^{|A|} ‖u‖² ‖v‖²; the
second is at most the diagonal mass 2^{-N} ∑_j |P̃_{jj}|², by Parseval for the
dephased image V diag(P̃_{jj}) V^*. The diagonal masses of the 4^{|L|} words
inside L sum to at most 2^{|L|}.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
open UntouchedSites UntouchedSites.ErrorLaw
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem card_config_real : (Fintype.card (S → Bool):ℝ) = (2:ℝ)^Fintype.card S := by
  rw [Fintype.card_fun, Fintype.card_bool]
  push_cast
  rfl

section Parseval
variable (A : Finset S)

/-- Mixed reduced matrix of two vectors on the sites of A. -/
def mixedReduced (u v : (S → Bool) → ℂ) : SpinMatrix {s // s ∈ A} :=
  fun η ξ => ∑ r, conj (u ((splitConfig A).symm (ξ,r)))*v ((splitConfig A).symm (η,r))

private theorem sum_split_config {G : Type*} [AddCommMonoid G] (g : (S → Bool) → G) :
    ∑ x, g x = ∑ ξ, ∑ r, g ((splitConfig A).symm (ξ,r)) := by
  rw [← Fintype.sum_prod_type fun p => g ((splitConfig A).symm p)]
  exact (Equiv.sum_comp (splitConfig A).symm g).symm

/-- A mixed matrix element of a word inside A is a trace against the mixed reduced matrix. -/
theorem expectation_mixed (Q : {s // s ∈ A} → Option (Fin 3)) (u v : (S → Bool) → ℂ) :
    ∑ x, ∑ y, conj (u x)*finitePauliMatrix (extendWord A Q) x y*v y =
      trace (finitePauliMatrix Q*mixedReduced A u v) := by
  have hP (ξ η : {s // s ∈ A} → Bool) (r r' : {s // ¬s ∈ A} → Bool) :
      finitePauliMatrix (extendWord A Q) ((splitConfig A).symm (ξ,r))
        ((splitConfig A).symm (η,r')) =
        finitePauliMatrix Q ξ η*(if r = r' then 1 else 0) := by
    rw [finitePauliMatrix_extendWord, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hinner (ξ : {s // s ∈ A} → Bool) (r : {s // ¬s ∈ A} → Bool) :
      ∑ y, conj (u ((splitConfig A).symm (ξ,r)))*
        finitePauliMatrix (extendWord A Q) ((splitConfig A).symm (ξ,r)) y*v y =
      ∑ η, conj (u ((splitConfig A).symm (ξ,r)))*finitePauliMatrix Q ξ η*
        v ((splitConfig A).symm (η,r)) := by
    rw [sum_split_config A]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [hP, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [sum_split_config A]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mixedReduced]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_congr rfl fun r _ => hinner ξ r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Mixed subsystem Parseval bound.** ∑_{W ⊆ A} |⟨u, W v⟩|² ≤ 2^{|A|} ‖u‖² ‖v‖². -/
theorem sum_normSq_mixed_le (u v : (S → Bool) → ℂ) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3),
      ‖∑ x, ∑ y, conj (u x)*finitePauliMatrix (extendWord A Q) x y*v y‖^2 ≤
        (2:ℝ)^A.card*((∑ x, ‖u x‖^2)*(∑ x, ‖v x‖^2)) := by
  have hcard : Fintype.card {s // s ∈ A} = A.card := Fintype.card_coe A
  have h2 : ((2:ℂ)^A.card) ≠ 0 := pow_ne_zero _ two_ne_zero
  have htr (Q : {s // s ∈ A} → Option (Fin 3)) :
      trace (finitePauliMatrix Q*mixedReduced A u v) =
        (2:ℂ)^A.card*pauliCoeff (mixedReduced A u v) Q := by
    rw [pauliCoeff_eq_trace, hcard, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hQ (Q : {s // s ∈ A} → Option (Fin 3)) :
      ‖∑ x, ∑ y, conj (u x)*finitePauliMatrix (extendWord A Q) x y*v y‖^2 =
        (2:ℝ)^A.card*((2:ℝ)^A.card*‖pauliCoeff (mixedReduced A u v) Q‖^2) := by
    rw [expectation_mixed, htr, norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  have hpars := sum_normSq_pauliCoeff (mixedReduced A u v)
  rw [hcard] at hpars
  rw [Finset.sum_congr rfl fun Q _ => hQ Q, ← Finset.mul_sum, ← Finset.mul_sum, hpars]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Cauchy–Schwarz on each entry of the mixed reduced matrix
  set Nu : ({s // s ∈ A} → Bool) → ℝ := fun ξ => ∑ r, ‖u ((splitConfig A).symm (ξ,r))‖^2
  set Nv : ({s // s ∈ A} → Bool) → ℝ := fun ξ => ∑ r, ‖v ((splitConfig A).symm (ξ,r))‖^2
  have hu : ∑ x, ‖u x‖^2 = ∑ ξ, Nu ξ := sum_split_config A fun x => ‖u x‖^2
  have hv : ∑ x, ‖v x‖^2 = ∑ ξ, Nv ξ := sum_split_config A fun x => ‖v x‖^2
  have hentry (η ξ : {s // s ∈ A} → Bool) : ‖mixedReduced A u v η ξ‖^2 ≤ Nu ξ*Nv η := by
    have h1 : ‖mixedReduced A u v η ξ‖ ≤ ∑ r, ‖u ((splitConfig A).symm (ξ,r))‖*
        ‖v ((splitConfig A).symm (η,r))‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      rw [norm_mul, RCLike.norm_conj]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  unfold frobSq
  calc ∑ η, ∑ ξ, ‖mixedReduced A u v η ξ‖^2 ≤ ∑ η, ∑ ξ, Nu ξ*Nv η :=
        Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun ξ _ => hentry η ξ
    _ = (∑ x, ‖u x‖^2)*(∑ x, ‖v x‖^2) := by
        rw [hu, hv, Finset.sum_mul_sum]
        exact Finset.sum_comm

/-- The columns of a unitary are unit vectors. -/
theorem sum_normSq_col {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S)) (j : S → Bool) :
    ∑ x, ‖U x j‖^2 = 1 := by
  have hUU : star U*U = 1 := Unitary.star_mul_self_of_mem hU
  apply Complex.ofReal_injective
  have h1 := congrFun (congrFun hUU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Entries of a conjugated matrix as matrix elements between columns. -/
theorem conj_entry (V M : SpinMatrix S) (k j : S → Bool) :
    (star V*M*V) k j = ∑ x, ∑ y, conj (V x k)*M x y*V y j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- In a unitary frame the entries (k, j) of the words inside A carry at most 2^{|A|}. -/
theorem sum_normSq_conj_entry_le {V : SpinMatrix S} (hV : V ∈ unitary (SpinMatrix S))
    (k j : S → Bool) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3),
      ‖(star V*finitePauliMatrix (extendWord A Q)*V) k j‖^2 ≤ (2:ℝ)^A.card := by
  have h := sum_normSq_mixed_le A (fun x => V x k) (fun x => V x j)
  rw [sum_normSq_col hV, sum_normSq_col hV, mul_one, mul_one] at h
  calc _ = ∑ Q : {s // s ∈ A} → Option (Fin 3),
        ‖∑ x, ∑ y, conj (V x k)*finitePauliMatrix (extendWord A Q) x y*V y j‖^2 :=
        Finset.sum_congr rfl fun Q _ => by rw [conj_entry]
    _ ≤ _ := h

omit [Fintype S] in
/-- Words inside A are determined by their letters on A. -/
theorem extendWord_injective : Function.Injective (extendWord (S := S) A) := by
  intro Q Q' h
  funext s
  have h1 : extendWord A Q s.1 = Q s := dif_pos s.2
  have h2 : extendWord A Q' s.1 = Q' s := dif_pos s.2
  rw [← h1, ← h2, h]

/-- A nonnegative function summed over the words inside A is at most its full sum. -/
theorem sum_extendWord_le (f : (S → Option (Fin 3)) → ℝ) (hf : ∀ W, 0 ≤ f W) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3), f (extendWord A Q) ≤ ∑ W, f W := by
  rw [← Finset.sum_image fun x _ y _ h => extendWord_injective A h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W _ _ => hf W
end Parseval

section Spectral
variable {H : SpinMatrix S} (hH : H.IsHermitian)

/-- Amplitude of the gap E_j - E_k, p = (j, k), in the coefficient of W of U_t P U_t^*. -/
def imageAmp (P : SpinMatrix S) (W : S → Option (Fin 3)) (p : (S → Bool) × (S → Bool)) : ℂ :=
  ((2:ℂ)^Fintype.card S)⁻¹*
    ((star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
      (hH.eigenvectorUnitary : SpinMatrix S)) p.2 p.1*
    (star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S)) p.1 p.2)

/-- **Spectral form of a Heisenberg image coefficient.** -/
theorem pauliCoeff_conj_evolution (P : SpinMatrix S) (W : S → Option (Fin 3)) (t : ℝ) :
    pauliCoeff (unitaryEvolution H t*P*star (unitaryEvolution H t)) W =
      ∑ p, imageAmp hH P W p*
        Complex.exp (-Complex.I*((hH.eigenvalues p.1-hH.eigenvalues p.2:ℝ):ℂ)*(t:ℂ)) := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hVdef
  set d : (S → Bool) → ℂ := fun i => Complex.exp (-(Complex.I*(t*hH.eigenvalues i))) with hd
  have hVV : star V*V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hVV' : V*star V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hU : unitaryEvolution H t = V*diagonal d*star V := unitaryEvolution_spectral hH t
  have hUs : star (unitaryEvolution H t) = V*diagonal (star d)*star V := by
    rw [hU, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (diagonal d),
      diagonal_conjTranspose, ← Matrix.mul_assoc]
  have htr : trace (finitePauliMatrix W*(unitaryEvolution H t*P*star (unitaryEvolution H t))) =
      trace ((star V*finitePauliMatrix W*V)*(diagonal d*(star V*P*V)*diagonal (star d))) := by
    calc trace (finitePauliMatrix W*(unitaryEvolution H t*P*star (unitaryEvolution H t)))
        = trace (V*star V*(finitePauliMatrix W*
            (unitaryEvolution H t*P*star (unitaryEvolution H t)))) := by
          rw [hVV', Matrix.one_mul]
      _ = trace (star V*(finitePauliMatrix W*
            (unitaryEvolution H t*P*star (unitaryEvolution H t)))*V) := by
          rw [Matrix.mul_assoc V (star V), Matrix.trace_mul_comm V]
      _ = _ := by
          rw [hUs, hU]
          congr 1
          simp only [Matrix.mul_assoc]
          rw [hVV, Matrix.mul_one]
  set N : SpinMatrix S := diagonal d*(star V*P*V)*diagonal (star d) with hN
  have hNe (j k : S → Bool) : N j k = d j*(star V*P*V) j k*star (d k) := by
    rw [hN, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  have hphase (j k : S → Bool) : d j*star (d k) =
      Complex.exp (-Complex.I*((hH.eigenvalues j-hH.eigenvalues k:ℝ):ℂ)*(t:ℂ)) := by
    simp only [hd, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have htrA (A' N' : SpinMatrix S) : trace (A'*N') = ∑ k, ∑ j, A' k j*N' j k := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [pauliCoeff_eq_trace, htr, htrA, Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hNe]
  have e : (star V*finitePauliMatrix W*V) k j*(d j*(star V*P*V) j k*star (d k)) =
      (star V*finitePauliMatrix W*V) k j*(star V*P*V) j k*(d j*star (d k)) := by ring
  rw [e, hphase, ← mul_assoc]
  rfl

include hH in
/-- The function t ↦ |c_W(U_t P U_t^*)|² is continuous. -/
theorem continuous_image_weight (P : SpinMatrix S) (W : S → Option (Fin 3)) :
    Continuous fun t : ℝ =>
      ‖pauliCoeff (unitaryEvolution H t*P*star (unitaryEvolution H t)) W‖^2 := by
  have e : (fun t : ℝ => ‖pauliCoeff (unitaryEvolution H t*P*star (unitaryEvolution H t)) W‖^2) =
      fun t : ℝ => ‖∑ p, imageAmp hH P W p*
        Complex.exp (-Complex.I*((hH.eigenvalues p.1-hH.eigenvalues p.2:ℝ):ℂ)*(t:ℂ))‖^2 :=
    funext fun t => by rw [pauliCoeff_conj_evolution]
  rw [e]
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).norm.pow 2

/-- Diagonal pairs (j, j). -/
def diagPairs : Finset ((S → Bool) × (S → Bool)) := univ.filter fun p => p.1 = p.2

theorem sum_diagPairs (f : (S → Bool) × (S → Bool) → ℂ) :
    ∑ p ∈ diagPairs, f p = ∑ j, f (j,j) := by
  rw [diagPairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Long-time mean square of c_W(U_t P U_t^*) for non-degenerate gaps. -/
def meanWeight (P : SpinMatrix S) (W : S → Option (Fin 3)) : ℝ :=
  ∑ p, (if p ∈ diagPairs then 0 else ‖imageAmp hH P W p‖^2)+
    ‖∑ p ∈ diagPairs, imageAmp hH P W p‖^2

/-- **Long-time mean of an image weight.** With non-degenerate gaps the window
means of |c_W(U_t P U_t^*)|² tend to meanWeight. -/
theorem tendsto_mean_image_weight (hmax : MaximallyProjectiveEnergy hH.eigenvalues)
    (P : SpinMatrix S) (W : S → Option (Fin 3)) (a : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a..T,
        ‖pauliCoeff (unitaryEvolution H t*P*star (unitaryEvolution H t)) W‖^2)/(T-a))
      atTop (𝓝 (meanWeight hH P W)) := by
  have hgap : ∀ p q : (S → Bool) × (S → Bool),
      hH.eigenvalues p.1-hH.eigenvalues p.2 = hH.eigenvalues q.1-hH.eigenvalues q.2 →
        p = q ∨ (p ∈ diagPairs ∧ q ∈ diagPairs) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ h
    rcases gap_of_maximallyProjective hmax h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp only at h1 h2
      left
      rw [h1, h2]
    · simp only at h1 h2
      right
      exact ⟨by simp [diagPairs, h1], by simp [diagPairs, h2]⟩
  have hZ : ∀ p ∈ diagPairs, hH.eigenvalues p.1-hH.eigenvalues p.2 = 0 := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2, sub_self]
  have h := tendsto_window_normSq (imageAmp hH P W)
    (fun p => hH.eigenvalues p.1-hH.eigenvalues p.2) a
  rw [sum_freq_pairs_of_gap _ _ diagPairs hgap hZ] at h
  refine h.congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [pauliCoeff_conj_evolution]

/-- Diagonal mass 2^{-N} ∑_j |P̃_{jj}|² of a matrix in the eigenbasis. -/
def diagMass (P : SpinMatrix S) : ℝ :=
  ((2:ℝ)^Fintype.card S)⁻¹*∑ j, ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*P*
    (hH.eigenvectorUnitary : SpinMatrix S)) j j‖^2

theorem diagMass_pauli (W : S → Option (Fin 3)) :
    diagMass hH (finitePauliMatrix W) = diagWeight hH W := rfl

/-- **Parseval for the dephased image.** Over all words, the coherent diagonal
parts of the amplitudes carry the diagonal mass. -/
theorem sum_normSq_diag_amp (P : SpinMatrix S) :
    ∑ W, ‖∑ p ∈ diagPairs, imageAmp hH P W p‖^2 = diagMass hH P := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hVdef
  have hVV : star V*V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  set e : (S → Bool) → ℂ := fun j => (star V*P*V) j j with he
  set Δ : SpinMatrix S := V*diagonal e*star V with hΔ
  have hcoef (W : S → Option (Fin 3)) : ∑ p ∈ diagPairs, imageAmp hH P W p = pauliCoeff Δ W := by
    have htr : trace (finitePauliMatrix W*Δ) = trace (star V*finitePauliMatrix W*V*diagonal e) := by
      calc trace (finitePauliMatrix W*Δ) = trace (finitePauliMatrix W*(V*diagonal e)*star V) := by
            rw [hΔ]
            simp only [Matrix.mul_assoc]
        _ = trace (star V*(finitePauliMatrix W*(V*diagonal e))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [sum_diagPairs, pauliCoeff_eq_trace, htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Finset.mul_sum]
    rfl
  have hfrob : frobSq Δ = ∑ j, ‖e j‖^2 := by
    apply Complex.ofReal_injective
    have hsD : star Δ = V*diagonal (star e)*star V := by
      rw [hΔ, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (diagonal e),
        diagonal_conjTranspose, ← Matrix.mul_assoc]
    have hprod : star Δ*Δ = V*(diagonal (star e)*diagonal e)*star V := by
      rw [hsD]
      calc V*diagonal (star e)*star V*Δ = V*diagonal (star e)*(star V*V)*diagonal e*star V := by
            rw [hΔ]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV, Matrix.mul_one, Matrix.mul_assoc V]
    rw [ofReal_frobSq_eq_trace, hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV,
      Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hpars := sum_normSq_pauliCoeff Δ
  have hpos : (0:ℝ) < (2:ℝ)^Fintype.card S := by positivity
  rw [Finset.sum_congr rfl fun W _ => by rw [hcoef W], diagMass]
  rw [hfrob] at hpars
  rw [← hpars, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Mean weight inside A.** For unitary P the long-time mean weight of the
image U_t P U_t^* on the words inside A is at most 2^{|A|-N} plus the diagonal mass. -/
theorem sum_meanWeight_le {P : SpinMatrix S} (hP : P ∈ unitary (SpinMatrix S)) (A : Finset S) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3), meanWeight hH P (extendWord A Q) ≤
      (2:ℝ)^A.card/(2:ℝ)^Fintype.card S+diagMass hH P := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hVdef
  have hV : V ∈ unitary (SpinMatrix S) := hH.eigenvectorUnitary.2
  have hPt : star V*P*V ∈ unitary (SpinMatrix S) :=
    mul_mem (mul_mem (Unitary.star_mem hV) hP) hV
  have hpos : (0:ℝ) < (2:ℝ)^Fintype.card S := by positivity
  set c : ℝ := ((2:ℝ)^Fintype.card S)⁻¹ with hc
  have hcn : ‖((2:ℂ)^Fintype.card S)⁻¹‖ = c := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  have hamp (Q : {s // s ∈ A} → Option (Fin 3)) (p : (S → Bool) × (S → Bool)) :
      ‖imageAmp hH P (extendWord A Q) p‖^2 =
        c^2*(‖(star V*P*V) p.1 p.2‖^2*‖(star V*finitePauliMatrix (extendWord A Q)*V) p.2 p.1‖^2) := by
    rw [imageAmp, norm_mul, norm_mul, hcn]
    ring
  have htot : ∑ p : (S → Bool) × (S → Bool), ‖(star V*P*V) p.1 p.2‖^2 = (2:ℝ)^Fintype.card S := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_normSq_col hPt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_config_real
  unfold meanWeight
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ Q : {s // s ∈ A} → Option (Fin 3), ∑ p,
          (if p ∈ diagPairs then 0 else ‖imageAmp hH P (extendWord A Q) p‖^2)
        ≤ ∑ Q : {s // s ∈ A} → Option (Fin 3), ∑ p, ‖imageAmp hH P (extendWord A Q) p‖^2 :=
          Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun p _ => by
            split_ifs
            · positivity
            · exact le_rfl
      _ = ∑ p, ∑ Q : {s // s ∈ A} → Option (Fin 3), ‖imageAmp hH P (extendWord A Q) p‖^2 :=
          Finset.sum_comm
      _ ≤ ∑ p : (S → Bool) × (S → Bool), c^2*(‖(star V*P*V) p.1 p.2‖^2*(2:ℝ)^A.card) := by
          refine Finset.sum_le_sum fun p _ => ?_
          simp only [hamp]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_normSq_conj_entry_le A hV p.2 p.1) (by positivity)) (by positivity)
      _ = c^2*(2:ℝ)^A.card*∑ p : (S → Bool) × (S → Bool), ‖(star V*P*V) p.1 p.2‖^2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = (2:ℝ)^A.card/(2:ℝ)^Fintype.card S := by
          rw [htot, hc]
          field_simp
  · calc ∑ Q : {s // s ∈ A} → Option (Fin 3), ‖∑ p ∈ diagPairs, imageAmp hH P (extendWord A Q) p‖^2
        ≤ ∑ W, ‖∑ p ∈ diagPairs, imageAmp hH P W p‖^2 :=
          sum_extendWord_le A (fun W => ‖∑ p ∈ diagPairs, imageAmp hH P W p‖^2)
            fun W => by positivity
      _ = diagMass hH P := sum_normSq_diag_amp hH P

/-- **Conserved parts of the words inside L.** Their diagonal masses sum to at most 2^{|L|}. -/
theorem sum_diagMass_le (L : Finset S) :
    ∑ Q : {s // s ∈ L} → Option (Fin 3), diagMass hH (finitePauliMatrix (extendWord L Q)) ≤
      (2:ℝ)^L.card := by
  have hpos : (0:ℝ) < (2:ℝ)^Fintype.card S := by positivity
  unfold diagMass
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc _ ≤ ((2:ℝ)^Fintype.card S)⁻¹*∑ _j : S → Bool, (2:ℝ)^L.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          sum_normSq_conj_entry_le L hH.eigenvectorUnitary.2 j j) (inv_nonneg.mpr hpos.le)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_config_real, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
end Spectral

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
