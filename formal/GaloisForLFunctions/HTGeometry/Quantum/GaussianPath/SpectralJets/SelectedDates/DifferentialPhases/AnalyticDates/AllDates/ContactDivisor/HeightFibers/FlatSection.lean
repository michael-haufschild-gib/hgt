import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.GraphSpecialization

/-! # The phase section of a graph with quadratic contact -/

open Set Filter MvPolynomial Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts
open private continuous_graph from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.GraphSpecialization
noncomputable section

/-- If the height approaches its value quadratically from the left,
every polynomial equation read along accumulating graph points has
a threshold section with both value and physical derivative zero. -/
theorem stationary_height_section {J K : Type*} [Field K] [Algebra K ℂ]
    (w : J→ℝ) {h : ℝ→ℝ} (hc : Continuous h) {v B : ℝ} (c : K)
    (hcv : algebraMap K ℂ c=(h v:ℂ))
    (hq : ∀ᶠ t in 𝓝[<] v, |h t-h v|≤B*|t-v|^2)
    (Q : Polynomial (MvPolynomial J K)) (hf : ∃ᶠ t in 𝓝[<] v, graphReading w h Q t=0) :
    let read (t : ℝ) := aeval (fun i => energyPhase (w i) t) (Q.eval (MvPolynomial.C c))
    read v=0 ∧ deriv read v=0 := by
  intro read
  let x : MvPolynomial J K := MvPolynomial.C c
  let a := Q.eval x
  have hd : Polynomial.X - Polynomial.C x ∣ Q-Polynomial.C a := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,a,sub_self]
  obtain ⟨R,hR⟩ := hd
  let T := graphReading w h R
  have eqn (t : ℝ) : graphReading w h Q t - read t=((h t:ℂ)-(h v:ℂ))*T t := by
    have hh := congrArg (fun P => graphReading w h P t) hR
    simpa only [graphReading,read,T,a,x,Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_mul,
      Polynomial.eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,hcv] using hh
  have hQv : graphReading w h Q v=0 := by
    by_contra hn
    exact hf (nhdsWithin_le_nhds ((continuous_graph w hc Q).continuousAt.eventually_ne hn))
  have hv : read v=0 := by simpa only [hQv,sub_self,zero_mul,zero_sub,neg_eq_zero] using eqn v
  refine ⟨hv,?_⟩
  by_contra hn
  have hlim := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.tendsto_slope.norm
  have hlow : Tendsto (fun t : ℝ => ‖read t‖/|t-v|) (𝓝[<] v) (𝓝 ‖deriv read v‖) := by
    simpa only [slope_def_module,hv,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
      using hlim.mono_left (nhdsLT_le_nhdsNE v)
  let M := ‖T v‖+1
  have hT : ∀ᶠ t in 𝓝[<] v, ‖T t‖<M := nhdsWithin_le_nhds
    ((continuous_graph w hc R).norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _))
  have hsmall : Tendsto (fun t : ℝ => B*M*|t-v|) (𝓝[<] v) (𝓝 0) := by
    have hc' : Continuous (fun t : ℝ => B*M*|t-v|) := by fun_prop
    have ht : Tendsto (fun t : ℝ => B*M*|t-v|) (𝓝[<] v) (𝓝 (B*M*|v-v|)) :=
      hc'.continuousAt.continuousWithinAt
    simpa only [sub_self,abs_zero,mul_zero] using ht
  apply hf
  filter_upwards [hq,hT,hsmall.eventually_lt hlow (norm_pos_iff.mpr hn),self_mem_nhdsWithin]
    with t hquad ht hlt htv hzero
  have hpos : 0 < |t-v| := abs_pos.mpr (sub_ne_zero.mpr (show t<v from htv).ne)
  have he := congrArg norm (eqn t)
  rw [hzero,zero_sub,norm_neg,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  apply ((lt_div_iff₀ hpos).mp hlt).not_ge
  calc ‖read t‖ = |h t - h v| * ‖T t‖ := he
       _ ≤ (B * |t-v|^2) * M := mul_le_mul hquad ht.le (norm_nonneg _) (hquad.trans' (abs_nonneg _))
       _ = B * M * |t-v| * |t-v| := by ring

#print axioms stationary_height_section
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
