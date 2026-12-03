import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.PhasePolynomial

/-! # Differentiation of a phase equation along the frozen flow -/

open MvPolynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts
noncomputable section

variable {J K : Type*} [Field K]

/-- Multiply each coefficient by the energy frequency of its monomial. -/
def weightCoefficients (u : (J →₀ ℕ) → K) (p : MvPolynomial J K) : MvPolynomial J K :=
  ⟨Finsupp.onFinset p.support (fun d => u d * p.coeff d) fun _ h =>
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)⟩

private theorem coeff_weight (u : (J →₀ ℕ) → K) (p : MvPolynomial J K) (d) :
    (weightCoefficients u p).coeff d=u d * p.coeff d := rfl

private theorem weight_support (u : (J →₀ ℕ) → K) (p : MvPolynomial J K) :
    (weightCoefficients u p).support ⊆ p.support := by
  intro d hd
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul (MvPolynomial.mem_support_iff.mp hd))

variable [Fintype J] [Algebra K ℂ]

private theorem expansion (w : J→ℝ) (p : MvPolynomial J K) (t : ℝ) :
    aeval (fun i => energyPhase (w i) t) p =
      ∑ d ∈ p.support, algebraMap K ℂ (p.coeff d)*energyPhase (monomialFrequency w d) t := by
  classical
  rw [aeval_def,eval₂_eq']
  apply sum_congr rfl
  intro d _
  change algebraMap K ℂ _*(∏ i, (energyPhase (w i) t)^(d i))=_
  congr 1
  simp only [energyPhase,←Complex.exp_nat_mul,←Complex.exp_sum]
  congr 1
  dsimp only [monomialFrequency]
  push_cast
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- The derivative is the reading of the frequency-weighted equation,
including at a zero of the original equation. -/
theorem phase_derivative (w : J→ℝ) (u : (J →₀ ℕ) → K)
    (hu : ∀ d, algebraMap K ℂ (u d)=(monomialFrequency w d:ℂ))
    (p : MvPolynomial J K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => aeval (fun i => energyPhase (w i) s) p)
      (-Complex.I * aeval (fun i => energyPhase (w i) t) (weightCoefficients u p)) t := by
  classical
  let b (d : J →₀ ℕ) : ℂ := -Complex.I*(monomialFrequency w d:ℂ)
  have term (d : J →₀ ℕ) : HasDerivAt
      (fun s : ℝ => algebraMap K ℂ (p.coeff d)*energyPhase (monomialFrequency w d) s)
      (algebraMap K ℂ (p.coeff d)*(energyPhase (monomialFrequency w d) t*b d)) t := by
    have h := (((hasDerivAt_id (t:ℂ)).const_mul (b d)).cexp.const_mul
      (algebraMap K ℂ (p.coeff d))).comp_ofReal
    simpa only [id_eq,mul_one,energyPhase,b] using h
  have hsum := HasDerivAt.fun_sum (u:=p.support) fun d _ => term d
  let F (d : J →₀ ℕ) := algebraMap K ℂ ((weightCoefficients u p).coeff d)*energyPhase (monomialFrequency w d) t
  have hext : ∑ d ∈ (weightCoefficients u p).support, F d = ∑ d ∈ p.support, F d :=
    sum_subset (weight_support u p) fun d _ hd => by
      dsimp only [F]
      rw [MvPolynomial.notMem_support_iff.mp hd,map_zero,zero_mul]
  have hslope : -Complex.I*aeval (fun i => energyPhase (w i) t) (weightCoefficients u p) =
      ∑ d ∈ p.support, algebraMap K ℂ (p.coeff d)*(energyPhase (monomialFrequency w d) t*b d) := by
    rw [expansion,hext,mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp only [F,b]
    rw [coeff_weight,map_mul,hu]
    ring
  rw [hslope]
  simpa only [expansion] using hsum

/-- A vanishing polynomial cannot divide its frequency derivative on a
nonzero torus when different monomials have different frequencies. -/
omit [Fintype J] in
theorem not_dvd_weight {u : (J →₀ ℕ) → K} (hu : Function.Injective u)
    {z : J→ℂ} (hz : ∀ i, z i≠0) {p : MvPolynomial J K} (hp : p≠0) (h : aeval z p=0) :
    ¬p ∣ weightCoefficients u p := by
  classical
  rintro ⟨q,hq⟩
  have deg : (weightCoefficients u p).totalDegree≤p.totalDegree :=
    Finset.sup_mono (weight_support u p)
  have hdeg : q.totalDegree=0 := by
    by_cases h₀ : q=0
    · simp [h₀]
    rw [hq,totalDegree_mul_of_isDomain hp h₀] at deg
    omega
  obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr hp
  let c := q.coeff 0
  have hscalar : weightCoefficients u p=C c*p := by
    calc _ = p*q := hq
         _ = q*p := mul_comm _ _
         _ = C c*p := congrArg (·*p) (totalDegree_eq_zero_iff_eq_C.mp hdeg)
  have eqw (d) (hd : d∈p.support) : u d=c := by
    apply mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hd)
    exact (coeff_weight u p d).symm.trans ((congrArg (coeff d) hscalar).trans (coeff_C_mul ..))
  have hs : p.support={a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ha,fun d hd => hu ((eqw d hd).trans (eqw a ha).symm)⟩
  have hmono : p=monomial a (p.coeff a) := by simpa only [hs,sum_singleton] using p.as_sum
  rw [hmono,aeval_monomial] at h
  exact (mul_ne_zero ((map_ne_zero (algebraMap K ℂ)).mpr (MvPolynomial.mem_support_iff.mp ha))
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i))) h

end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
