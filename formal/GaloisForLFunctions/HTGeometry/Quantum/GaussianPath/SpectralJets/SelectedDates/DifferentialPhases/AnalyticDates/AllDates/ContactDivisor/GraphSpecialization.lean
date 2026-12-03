import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.PhysicalContacts

/-! # Specializing the exact gate-distance graph at a tied first return -/

open Set Filter MeasureTheory MvPolynomial Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts PrecisionReturns PhaseBoundary
open SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

variable {J K : Type*} [Field K] [Algebra K ℂ]

/-- A polynomial in the excess above the target error. Its coefficients
are polynomials in the relative phases of the evolution. -/
def graphReading (w : J→ℝ) (h : ℝ→ℝ) (Q : Polynomial (MvPolynomial J K)) (t : ℝ) : ℂ :=
  Q.eval₂ (aeval (fun i => energyPhase (w i) t)).toRingHom (h t:ℂ)

private theorem continuous_read (w : J→ℝ) (q : MvPolynomial J K) :
    Continuous (fun t : ℝ => aeval (fun i => energyPhase (w i) t) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using (continuous_const (y:=algebraMap K ℂ a))
  | add a b ha hb => exact (ha.add hb).congr fun _ => (map_add _ a b).symm
  | mul_X a i ha =>
    have hz : Continuous (fun t : ℝ => energyPhase (w i) t) := by unfold energyPhase; fun_prop
    exact (ha.mul hz).congr fun t => by simp only [Pi.mul_apply,map_mul,aeval_X]

private theorem continuous_graph (w : J→ℝ) {h : ℝ→ℝ} (hh : Continuous h)
    (Q : Polynomial (MvPolynomial J K)) : Continuous (graphReading w h Q) := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => exact (ha.add hb).congr fun t => (Polynomial.eval₂_add ..).symm
  | monomial n a =>
    apply ((continuous_read w a).mul ((Complex.continuous_ofReal.comp hh).pow n)).congr
    intro t
    exact (Polynomial.eval₂_monomial ..).symm

/-- At a shared return the excess is flatter than a simple phase zero.
Separating the constant coefficient of a height polynomial then forces
that coefficient to vanish at least twice. -/
private theorem square_of_graph (w : J→ℝ) {h : ℝ→ℝ} (hc : Continuous h) {v : ℝ} (h₀ : h v=0)
    (p : MvPolynomial J K) :
    let read (q : MvPolynomial J K) (t : ℝ) := aeval (fun i => energyPhase (w i) t) q
    (∀ q, read q v=0 ↔ p ∣ q) →
    (∀ r, read r v≠0 → ∀ M : ℝ, 0<M → ∀ᶠ t in 𝓝[<] v, M * |h t| < ‖read (p*r) t‖) →
    ∀ Q : Polynomial (MvPolynomial J K), (∃ᶠ t in 𝓝[<] v, graphReading w h Q t=0) → p^2 ∣ Q.coeff 0 := by
  intro read hk hflat Q hQ
  let T := graphReading w h Q.divX
  have hcoeff (t : ℝ) : T t*(h t:ℂ)+read (Q.coeff 0) t=graphReading w h Q t := by
    have he := congrArg (fun a => graphReading w h a t) Q.divX_mul_X_add
    simpa only [T,read,graphReading,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,
      Polynomial.eval₂_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using he
  have hQv : graphReading w h Q v=0 := by
    by_contra hn
    exact hQ (nhdsWithin_le_nhds ((continuous_graph w hc Q).continuousAt.eventually_ne hn))
  have hv : read (Q.coeff 0) v=0 := by
    simpa only [h₀,Complex.ofReal_zero,mul_zero,zero_add,hQv] using hcoeff v
  obtain ⟨r,hr⟩ := (hk _).mp hv
  have hr₀ : read r v=0 := by
    by_contra hn
    let M := ‖T v‖+1
    have hM : 0<M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have htv : ∀ᶠ t in 𝓝[<] v, ‖T t‖<M :=
      nhdsWithin_le_nhds ((continuous_graph w hc Q.divX).norm.continuousAt.eventually_lt
        continuousAt_const (lt_add_one _))
    apply hQ
    filter_upwards [htv,hflat r hn M hM] with t htv' hsmall ht
    have he : read (p*r) t= -(T t*(h t:ℂ)) := by
      rw [←hr]
      exact eq_neg_of_add_eq_zero_right ((hcoeff t).trans ht)
    rw [he,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hsmall
    exact hsmall.not_ge (mul_le_mul_of_nonneg_right htv'.le (abs_nonneg _))
  obtain ⟨a,ha⟩ := (hk r).mp hr₀
  exact ⟨a,by rw [hr,ha,pow_two,mul_assoc]⟩

/-- For every original first return at error one tenth, a squarefree
nonzero specialization of a polynomial equation for the incoming distance
with one extra bond sweep forces that sweep to advance the return.
If the dates coincide, every such specialization contains the square of
the same irreducible relative-phase factor. -/
theorem gaussian_sweep_graph_specializations :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H := PhaseBoundary.FiniteCertificates.BudgetComparisons.generator u
      let F := algebraicClosure (sampledField ℚ x) ℂ
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget N
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s≤P, let v := firstVisit H σ s (1/10)
          let S := s+(N-1)
          let h (t : ℝ) := orbitCircuitDistance H S t-1/10
          ∃ b : Bits N, let J := {i : Bits N // i≠b}
            let w := projectiveFrequency E b
            ∃ p : MvPolynomial J F, Irreducible p ∧ aeval (fun i => energyPhase (w i) v) p=0 ∧
              (firstVisit H σ S (1/10)<v ∨ ∀ Q : Polynomial (MvPolynomial J F),
                (∃ᶠ t in 𝓝[<] v, graphReading w h Q t=0) → p^2 ∣ Q.coeff 0) := by
  filter_upwards [gaussian_sweep_tie_flatness] with ω hω
  filter_upwards [hω] with k hk
  intro N u x H F E P
  obtain ⟨σ,hσ,hcross,hpre,hvis⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro s hs v S h
  obtain ⟨b,p,hp,hzero,hkernel,halt⟩ := hvis s hs
  refine ⟨b,p,hp,hzero,?_⟩
  rcases halt with he | ⟨he,hflat⟩
  · exact Or.inl he
  · exact Or.inr (square_of_graph (projectiveFrequency E b)
      ((orbitCircuitDistance_lipschitz H S).continuous.sub continuous_const) (sub_eq_zero.mpr he) p hkernel hflat)

#print axioms gaussian_sweep_graph_specializations
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
