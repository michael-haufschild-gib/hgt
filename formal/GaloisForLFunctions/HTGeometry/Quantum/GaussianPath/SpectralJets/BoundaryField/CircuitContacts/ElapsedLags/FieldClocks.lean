import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.LocalActions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.ClockProjection

/-! # Algebraic field clocks and the exceptional lags of a closing energy pair -/

open Filter Topology Set MeasureTheory Matrix Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section

/-- At a fixed closing winding, each balanced action contributes only
countably many candidate lags, read from pairs of rational field settings. -/
def exceptionalLags {J : Type*} [Fintype J] (κ : ℝ) (a : ℝ→ℝ) (w : J→ℝ→ℝ) : Set ℝ :=
  ⋃ m : J→ℤ, {d ∈ fieldSecants κ a (fun y => ∑ i, (m i:ℝ)*w i y) |
    m≠0 ∧ ∃ y c : ℝ, ∀ᶠ z in 𝓝 y, (κ/a z-d)*(∑ i, (m i:ℝ)*w i z)=c}

theorem countable_exceptionalLags {J : Type*} [Fintype J] (κ : ℝ) (a : ℝ→ℝ) (w : J→ℝ→ℝ) :
    (exceptionalLags κ a w).Countable :=
  countable_iUnion fun m => (countable_fieldSecants κ a (fun y => ∑ i, (m i:ℝ)*w i y)).mono
    (fun _ hd => hd.1)

/-- Simple energies give algebraic germs for both the inverse closing
gap and each shifted phase action. -/
private theorem shifted_germ {A W : ℂ→ℂ} (κ d : ℝ) (hA : AnalyticAt ℂ A 0) (hW : AnalyticAt ℂ W 0)
    (hA₀ : A 0≠0) (ha : IsAlgebraic (RatFunc ℂ) (ofMero A hA.meromorphicAt))
    (hw : IsAlgebraic (RatFunc ℂ) (ofMero W hW.meromorphicAt)) :
    let g (z : ℂ) := (-Complex.I*((κ:ℂ)*(A z)⁻¹-(d:ℂ)))*W z
    ∃ hg : AnalyticAt ℂ g 0, IsAlgebraic (RatFunc ℂ) (ofMero g hg.meromorphicAt) := by
  intro g
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul ((analyticAt_const.mul (hA.inv hA₀)).sub analyticAt_const)).mul hW
  let K := (algebraicClosure (RatFunc ℂ) MeroGerm).restrictScalars ℂ
  have hm := K.mul_mem (K.mul_mem (K.algebraMap_mem (-Complex.I))
    (K.sub_mem (K.mul_mem (K.algebraMap_mem (κ:ℂ)) (K.inv_mem
      (show ofMero A hA.meromorphicAt∈K from mem_algebraicClosure_iff.mpr ha))) (K.algebraMap_mem (d:ℂ))))
    (show ofMero W hW.meromorphicAt∈K from mem_algebraicClosure_iff.mpr hw)
  simp only [algebraMap_complex_meroGerm,ofMero_inv,ofMero_mul,ofMero_sub] at hm
  exact ⟨hg,mem_algebraicClosure_iff.mp hm⟩

/-- Off the exceptional secants, subtracting the lag from the closing
date preserves horizontal nonconstancy of every nonzero integer action. -/
theorem closing_clock_tests {J : Type*} [Fintype J] (κ : ℝ) (a : ℝ→ℝ) (w : J→ℝ→ℝ)
    (hfin : ∀ m : J→ℤ, m≠0 → ∀ b : ℝ, {z | (∑ i, (m i:ℝ)*w i z)=b}.Finite)
    (hreg : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), a y≠0 ∧ AnalyticAt ℝ a y ∧ (∀ i, AnalyticAt ℝ (w i) y) ∧
      ∃ A : ℂ→ℂ, ∃ hA : AnalyticAt ℂ A 0, IsAlgebraic (RatFunc ℂ) (ofMero A hA.meromorphicAt) ∧
        (∀ᶠ v : ℝ in 𝓝 0, A v=(a (y+v):ℂ)) ∧
        ∃ W : J→ℂ→ℂ, ∃ hW : ∀ i, AnalyticAt ℂ (W i) 0,
          (∀ i, IsAlgebraic (RatFunc ℂ) (ofMero (W i) (hW i).meromorphicAt)) ∧
          ∀ᶠ v : ℝ in 𝓝 0, ∀ i, W i v=(w i (y+v):ℂ))
    (S : Set ℝ) (hS : volume S=0) (p : MvPolynomial J ℂ[X]) (hp : p≠0) :
    ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ d∈S \ exceptionalLags κ a w,
      p.eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue w (κ/a y-d) y)≠0 := by
  apply null_lags_phase_test w (fun z => κ/a z) _ (measure_mono_null sdiff_subset hS) p hp
  filter_upwards [hreg] with y ⟨hn,ha,hw,A,hA,haA,hrA,W,hW,haW,hrW⟩
  refine ⟨analyticAt_const.div ha hn,hw,?_⟩
  intro d hd
  have hA₀ : A 0≠0 := by
    have h := hrA.self_of_nhds
    simp only [Complex.ofReal_zero,add_zero] at h
    exact h.trans_ne (Complex.ofReal_ne_zero.mpr hn)
  let g (i : J) (z : ℂ) := (-Complex.I*((κ:ℂ)*(A z)⁻¹-(d:ℂ)))*W i z
  choose hg hag using fun i => shifted_germ κ d hA (hW i) hA₀ haA (haW i)
  have hr : ∀ᶠ v : ℝ in 𝓝 0, ∀ i, g i v=(-Complex.I*((κ/a (y+v)-d:ℝ):ℂ))*(w i (y+v):ℂ) := by
    filter_upwards [hrA,hrW] with v hv hv' i
    simp only [g,hv,hv',Complex.ofReal_sub,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  refine ⟨g,hg,hag,?_,hr⟩
  intro m hm
  let u z := ∑ i, (m i:ℝ)*w i z
  intro c he
  have hreal := constant_real_action (κ:=κ) (d:=d) (y:=y) a u (F:=fun z => ∑ i, (m i:ℂ)*g i z)
    (Finset.analyticAt_fun_sum Finset.univ (fun i _ => analyticAt_const.mul (hg i))).continuousAt
  apply hd.2
  apply mem_iUnion.mpr
  refine ⟨m,?_⟩
  suffices h : ∀ᶠ z in 𝓝 y, (κ/a z-d)*u z= -c.im from
    ⟨lag_mem_fieldSecants κ d (-c.im) y a u (hfin m hm) h,hm,y,-c.im,h⟩
  apply hreal ?_ he
  filter_upwards [hr] with v hv
  simp only [u,hv,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms closing_clock_tests
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
