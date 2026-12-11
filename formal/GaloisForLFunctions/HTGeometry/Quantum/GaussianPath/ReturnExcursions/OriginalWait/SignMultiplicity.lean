import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.Multiplicity.Rounding
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignTrace

/-! # Exact spectral multiplicity at the original scalar return midpoint

Every successful circuit for the midpoint, even after a change of basis,
repeats the branch's negative multiplicity in whole spectator blocks.
-/
open Matrix Finset MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
open EmptyVisitFlux.Subdivisions PrecisionReturns SpectralApproximation.Multiplicity
open private sign_sum sign_cases from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignTrace
open private compose_error from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.TransverseReturns.FirstWait
open private rephase_norm from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints
noncomputable section

private theorem reflection_algebra {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) :
    let R := anchoredSpectralBooleanReflection e V x
    R*R=1 ∧ R.IsHermitian ∧ R.trace=((d+1:ℕ):ℂ)-2*(negativeSignCount x:ℂ) ∧ ‖R‖ ≤ 1 := by
  classical
  let b := anchoredBooleanPacket x ∘ e
  let F := Unitary.conjStarAlgAut ℂ (Register K) V
  let R := F (diagonal b)
  have hR : R*R=1 := by
    change F (diagonal b)*F (diagonal b)=1
    rw [←map_mul,Matrix.diagonal_mul_diagonal]
    have he (i) : b i*b i=1 := by rcases sign_cases x (e i) with h|h <;> simp [b,h]
    rw [show (fun i => b i*b i)=fun _ => 1 from funext he,Matrix.diagonal_one,map_one]
  have hH : R.IsHermitian := by
    dsimp only [R,F]
    rw [Unitary.conjStarAlgAut_apply]
    apply isHermitian_mul_mul_conjTranspose
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    change star (b i)=b i
    rcases sign_cases x (e i) with h|h <;> simp [b,h]
  have htrace : R.trace=((d+1:ℕ):ℂ)-2*(negativeSignCount x:ℂ) := by
    dsimp only [R,F]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,V.property.1,one_mul,Matrix.trace_diagonal]
    exact (e.sum_comp _).trans (sign_sum x)
  refine ⟨hR,hH,htrace,?_⟩
  change ‖V.val*diagonal b*star V.val‖ ≤ 1
  rw [l2_opNorm_unitary_conj_eq V.property,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rcases sign_cases x (e i) with h|h <;> simp [b,h]

/-- Every untouched wire forces a factor of two in the negative multiplicity,
including for nonunitary approximants and for arbitrary eigenbases. -/
theorem sign_supported_divides {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) {S : Finset (Fin K)}
    {Q : Register K} (hQ : IsSiteSupported S Q) (he : ‖anchoredSpectralBooleanReflection e V x-Q‖<1) :
    2^(K-S.card) ∣ negativeSignCount x := by
  classical
  let R := anchoredSpectralBooleanReflection e V x
  obtain ⟨hR,hH,htrace,_⟩ := reflection_algebra e V x
  obtain ⟨k,hk⟩ := trace_site_spectators R hR hH hQ he
  let a := S.card
  let m := 2^(K-a)
  have hd : d+1=(2^a)*m := by
    have he := Fintype.card_congr e
    simp at he
    have ha : a ≤ K := by simpa only [card_univ,Fintype.card_fin] using S.card_le_univ
    dsimp only [m]
    rw [←pow_add,show a+(K-a)=K by omega]
    exact he.symm
  change R.trace=(((2^a:ℕ):ℂ)-2*k)*(m:ℂ) at hk
  rw [htrace,hd,Nat.cast_mul] at hk
  have he : (negativeSignCount x:ℂ)=(m:ℂ)*(k:ℂ) := by linear_combination -(1/2:ℂ)*hk
  exact ⟨k,by exact_mod_cast he⟩

/-- An error strictly below one forces the standard spectator divisor
for every fitting circuit. An odd negative multiplicity requires every wire. -/
theorem sign_spectator_divides {K d s : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) {ε : ℝ} (hε : ε<1)
    (hfit : HasProjectiveCircuitApproximation K ε s (anchoredSpectralBooleanReflection e V x)) :
    2^(K-2*s) ∣ negativeSignCount x := by
  obtain ⟨z,_,C,hC,he⟩ := hfit
  have hd := sign_supported_divides e V x
    (IsSiteSupported.complex_smul z C.isSiteSupported_touchedSites) (he.trans_lt hε)
  exact dvd_trans (Nat.pow_dvd_pow _ (by have := C.card_touchedSites_le; omega)) hd

private theorem midpoint_basis_fit {K d s : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) (U : Register K)
    (hshadow : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19)
    {ε : ℝ} (hfit : HasProjectiveCircuitApproximation K ε s (W.val*U*star W.val)) :
    HasProjectiveCircuitApproximation K (1/19+ε) s (anchoredSpectralBooleanReflection e (W*V) x) := by
  obtain ⟨z,hz,hshadow⟩ := hshadow
  let R := anchoredSpectralBooleanReflection e V x
  have hR : anchoredSpectralBooleanReflection e (W*V) x=W.val*R*star W.val := by
    change (W.val*V.val)*diagonal (anchoredBooleanPacket x ∘ e)*star (W.val*V.val)=
      W.val*(V.val*diagonal (anchoredBooleanPacket x ∘ e)*star V.val)*star W.val
    rw [star_mul]
    simp only [mul_assoc]
  apply compose_error _ hfit
  refine ⟨z⁻¹,by simp [hz],?_⟩
  rw [hR,←Matrix.smul_mul,←Matrix.mul_smul,←Matrix.sub_mul,←Matrix.mul_sub,l2_opNorm_unitary_conj_eq W.property]
  have he := rephase_norm R U z 1 hz
  rw [mul_one,one_smul,norm_sub_rev (z • R) U] at he
  exact he.le.trans hshadow

/-- A good fit to the absolute half-date transfers to the selected reflection
with error enlarged by at most 1/19, in every common change of basis. -/
theorem midpoint_spectator_divides {K d s : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) (U : Register K)
    (hshadow : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19)
    {ε : ℝ} (hε : ε<18/19) (hfit : HasProjectiveCircuitApproximation K ε s (W.val*U*star W.val)) :
    2^(K-2*s) ∣ negativeSignCount x := by
  exact sign_spectator_divides e (W*V) x (by linarith only [hε]) (midpoint_basis_fit e V W x U hshadow hfit)

/-- After the first near-Hilbert crossing, the unique branch selected by
the original first scalar visit imposes the exact spectator divisor on
every midpoint circuit at fixed physical error, including in any free basis. -/
theorem gaussian_original_midpoint_spectator_divides :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ (d : ℕ) (e : (Fin K → Bool) ≃ Fin (d+1)),
          let v := firstVisit H σ 0 (1/10)
          let U := unitaryEvolution H.val (v/2)
          ∃ x : Fin d → Bool,
            (∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e H.2.isHermitian.eigenvectorUnitary x‖ ≤ 1/19) ∧
            ∀ (W : unitaryGroup (Fin K → Bool) ℂ) (ε : ℝ), ε<18/19 → ∀ s : ℕ,
              HasProjectiveCircuitApproximation K ε s (W.val*U*star W.val) →
                2^(K-2*s) ∣ negativeSignCount x := by
  filter_upwards [gaussian_original_scalar_midpoint_sign] with ω h
  filter_upwards [h] with k h
  intro K u H P
  obtain ⟨σ,hσ,hlevel,hpre,hbranch⟩ := h
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro d e v U
  obtain ⟨x,hx,_⟩ := hbranch d e
  exact ⟨x,hx,fun W _ he _ hf => midpoint_spectator_divides e _ W x U hx he hf⟩

#print axioms sign_supported_divides
#print axioms sign_spectator_divides
#print axioms gaussian_original_midpoint_spectator_divides
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
