import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.GapClusters
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SizeCertificate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.AllTimes
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation

/-!
# Level clusters and the onset of linear gate complexity

A unitary within ε of a circuit of s gates has Pauli mass at least 1 - ε² on words of at most
2s letters. For e^{-itH} each Pauli coefficient is a single-level sum
2^{-K} ∑_j (V*WV)_{jj} e^{-iE_j t}, whose weights have total square at most 2^{-K}. Hence the
record average of the Pauli mass on short words is a bilinear form in these weights, with kernel
on pairs of levels of modulus at most κ_T(E_j - E_k). By the Schur test, if every level has
kernel row sum at most C, the average is at most C N_{2s} 2^{-K}, with N_{2s} the number of words
of at most 2s letters.

So if C N_{2s} 2^{-K} < 1 - ε², every record of length T contains a date of complexity above s.
For levels that do not cluster at scale 1/T, C stays bounded, and N_{2s} ≤ ∑_{k ≤ 2s} C(K,k) 3^k
is below 2^K for s up to a constant times K. Linear gate complexity is then reached on every
record of length T, a condition on level spacings alone, for every Hamiltonian.
-/

open Finset Filter Topology MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
open ShallowTargets ShallowTargets.SpreadTail ShallowTargets.SpreadRecords SharpOccupation
open UntouchedSites.ErrorLaw
noncomputable section

variable {n : ℕ}

/-- Number of Pauli words with at most m letters. -/
def shortWords (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun W : Fin n → Option (Fin 3) => (labelSupport W).card ≤ m).card

/-- **Level clusters force linear complexity.** For any Hamiltonian H on K qubits, T > 0 and
C ≥ 0: if every level E_j has record-kernel row sum ∑_k κ_T(E_j - E_k) at most C, and
C · N_{2s} < (1 - ε²) 2^K, then every record [u, u + T] contains a date at which no circuit of at
most s gates is within ε of e^{-itH} up to a phase. -/
theorem gate_onset_of_level_clusters (H : selfAdjoint (Register n)) {s : ℕ} {ε T C : ℝ}
    (hT : 0 < T)
    (hclu : ∀ j : Fin n → Bool, ∑ k, gapKernel T (H.2.isHermitian.eigenvalues j-
      H.2.isHermitian.eigenvalues k) ≤ C)
    (hsmall : C*(shortWords n (2*s):ℝ) < (1-ε^2)*2^n) (u : ℝ) :
    ∃ t ∈ Icc u (u+T), t ∉ visitSet H s ε := by
  obtain ⟨E, hE⟩ : ∃ E, E = H.2.isHermitian.eigenvalues := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Register n, V = (H.2.isHermitian.eigenvectorUnitary : Register n) :=
    ⟨_, rfl⟩
  rw [← hE] at hclu
  by_contra hall
  push Not at hall
  set Ws := Finset.univ.filter fun W : Fin n → Option (Fin 3) => (labelSupport W).card ≤ 2*s
    with hWs
  let a : (Fin n → Option (Fin 3)) → (Fin n → Bool) → ℂ :=
    fun W j => ((2:ℂ)^n)⁻¹*(star V*finitePauliMatrix W*V) j j
  have hcoef (W : Fin n → Option (Fin 3)) (t : ℝ) : pauliCoeff (unitaryEvolution H.val t) W =
      ∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ)) := by
    rw [pauliCoeff_evolution H.2.isHermitian t W, ← hE, ← hV, Fintype.card_fin, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [a]
    rw [← mul_assoc]
    congr 2
    ring
  have hmass (t : ℝ) : sizeMass (2*s) (unitaryEvolution H.val t) =
      ∑ W ∈ Ws, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2 := by
    unfold sizeMass
    exact sum_congr rfl fun W _ => by rw [hcoef]
  have hfit : ∀ t ∈ Icc u (u+T), 1-ε^2 ≤ sizeMass (2*s) (unitaryEvolution H.val t) :=
    fun t ht => sizeMass_ge_of_approximation (unitaryEvolution_mem_unitary H.2 t) (hall t ht)
  have hcontW (W : Fin n → Option (Fin 3)) :
      Continuous fun t : ℝ => ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2 :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2
  have ha (W : Fin n → Option (Fin 3)) : ∑ j, ‖a W j‖^2 ≤ 1/(2:ℝ)^n := by
    have hVu : V ∈ unitary (Register n) := hV ▸ (H.2.isHermitian.eigenvectorUnitary).2
    have hu : star V*finitePauliMatrix W*V ∈ unitary (Register n) :=
      mul_mem (mul_mem (Unitary.star_mem hVu) (finitePauliMatrix_mem_unitary W)) hVu
    have h1 (j : Fin n → Bool) : ‖a W j‖^2 ≤ (1/(2:ℝ)^n)^2 := by
      simp only [a]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow]
      have h2 := (norm_entry_le_l2_opNorm _ j j).trans (CStarRing.norm_of_mem_unitary hu).le
      rw [one_div, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h2)
    calc ∑ j, ‖a W j‖^2 ≤ ∑ _j : Fin n → Bool, (1/(2:ℝ)^n)^2 := Finset.sum_le_sum fun j _ => h1 j
      _ = 1/(2:ℝ)^n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          field_simp
  have hint (W : Fin n → Option (Fin 3)) :
      ∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2 ≤
        T*(C*(1/(2:ℝ)^n)) := by
    have hexp (t : ℝ) := normSq_expSum_eq (a W) E t
    have hcI (w : (Fin n → Bool) × (Fin n → Bool)) :
        Continuous fun t : ℝ => a W w.1*conj (a W w.2)*Complex.exp (-Complex.I*((E w.1-E w.2 : ℝ):ℂ)*(t:ℂ)) := by
      fun_prop
    have hC : ((∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2 : ℝ) : ℂ) =
        ∑ w : (Fin n → Bool) × (Fin n → Bool),
          a W w.1*conj (a W w.2)*∫ t in u..u+T, Complex.exp (-Complex.I*((E w.1-E w.2 : ℝ):ℂ)*(t:ℂ)) := by
      rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr fun t _ => hexp t,
        intervalIntegral.integral_finsetSum fun w _ => (hcI w).intervalIntegrable _ _]
      exact sum_congr rfl fun w _ => intervalIntegral.integral_const_mul _ _
    have hnorm : |∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2| ≤
        ∑ w : (Fin n → Bool) × (Fin n → Bool), ‖a W w.1‖*‖a W w.2‖*(T*gapKernel T (E w.1-E w.2)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC]
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (norm_integral_gap_le hT _ u) (by positivity)
    have hschur := schur_bound Finset.univ (a W) (fun j k => gapKernel T (E j-E k))
      (fun j k => gapKernel_nonneg T _ hT)
      (fun j k => by rw [show E k-E j = -(E j-E k) by ring, gapKernel_neg]) (C := C)
      fun j _ => hclu j
    have hsum : ∑ w : (Fin n → Bool) × (Fin n → Bool), ‖a W w.1‖*‖a W w.2‖*(T*gapKernel T (E w.1-E w.2)) =
        T*∑ j, ∑ k, ‖a W j‖*‖a W k‖*gapKernel T (E j-E k) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact sum_congr rfl fun k _ => by ring
    have hC0 : 0 ≤ C := (Finset.sum_nonneg fun k _ => gapKernel_nonneg T _ hT).trans
      (hclu (fun _ => false))
    calc ∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2
        ≤ |∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2| := le_abs_self _
      _ ≤ _ := hnorm
      _ = _ := hsum
      _ ≤ T*(C*∑ j, ‖a W j‖^2) := mul_le_mul_of_nonneg_left hschur hT.le
      _ ≤ T*(C*(1/(2:ℝ)^n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha W) hC0) hT.le
  have hlow : (1-ε^2)*T ≤ ∫ t in u..u+T, sizeMass (2*s) (unitaryEvolution H.val t) := by
    have hcm : Continuous fun t => sizeMass (2*s) (unitaryEvolution H.val t) := by
      have : (fun t : ℝ => sizeMass (2*s) (unitaryEvolution H.val t)) =
          fun t : ℝ => ∑ W ∈ Ws, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2 := funext hmass
      rw [this]
      exact continuous_finsetSum _ fun W _ => hcontW W
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u+T)
      intervalIntegrable_const (hcm.intervalIntegrable _ _) (fun t ht => hfit t ht)
    rw [intervalIntegral.integral_const, show u+T-u = T by ring, smul_eq_mul] at h
    linarith
  have hup : ∫ t in u..u+T, sizeMass (2*s) (unitaryEvolution H.val t) ≤
      T*(C*(1/(2:ℝ)^n))*Ws.card := by
    rw [intervalIntegral.integral_congr fun t _ => hmass t,
      intervalIntegral.integral_finsetSum fun W _ => (hcontW W).intervalIntegrable _ _]
    calc ∑ W ∈ Ws, ∫ t in u..u+T, ‖∑ j, a W j*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ))‖^2
        ≤ ∑ _W ∈ Ws, T*(C*(1/(2:ℝ)^n)) := Finset.sum_le_sum fun W _ => hint W
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (Ws.card:ℝ) = shortWords n (2*s) := rfl
  have h2n : (0:ℝ) < 2^n := by positivity
  have hkey : (1-ε^2)*T ≤ T*(C*(1/(2:ℝ)^n))*(shortWords n (2*s):ℝ) := by
    rw [← hcard]; linarith
  have hkey' : (1-ε^2)*2^n ≤ C*(shortWords n (2*s):ℝ) := by
    have h3 : (1-ε^2)*T*2^n ≤ T*(C*(shortWords n (2*s):ℝ)) := by
      have := mul_le_mul_of_nonneg_right hkey h2n.le
      calc (1-ε^2)*T*2^n ≤ T*(C*(1/(2:ℝ)^n))*(shortWords n (2*s):ℝ)*2^n := this
        _ = T*(C*(shortWords n (2*s):ℝ)) := by field_simp
    nlinarith
  linarith

#print axioms gate_onset_of_level_clusters

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
