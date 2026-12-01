import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.SegmentRelations
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.RetimedCurves
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.LineActions

/-! # Independent physical phases along a retimed coupling segment -/

open Set Matrix Filter Finset Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open AlgebraicCurves
noncomputable section

/-- Along a separating segment, a nonzero analytic clock leaves all
but one of the relative phases algebraically independent over the
algebraic functions of the segment coordinate. -/
theorem physical_line_phases {n d : ℕ} (hd : 0<d)
    {P : Fin n → Matrix (Fin (d+2)) (Fin (d+2)) ℂ} (hP : ∀ i, (P i).IsHermitian)
    (x y : Fin n → ℝ) (clock : ℂ → ℂ) (hc : AnalyticAt ℂ clock 0) (hc0 : clock 0≠0)
    (hseg : ∀ t∈Icc (0:ℝ) 1, x+t • (y-x)∈simpleEnsembleLocus hP) :
    let E := sortedEnsembleSpectrum hP
    let a (z : Fin n → ℝ) (m : Fin (d+1) → ℤ) := ∑ i, (m i:ℝ)*(E z i.succ-E z 0)
    (∀ m, m≠0 → a x m≠0) →
    (∀ (m l : Fin (d+1) → ℤ) (j : Fin (d+1)), m j≠0 → l j=0 → l≠0 →
      a x m*a y l≠a x l*a y m) →
    ∃ σ : Fin d → Fin (d+1), ∃ f : Fin d → ℂ → ℂ, ∃ hf : ∀ j, AnalyticAt ℂ (f j) 0,
      AlgebraicIndependent curveField (fun j => ofMero (f j) (hf j).meromorphicAt) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ j, f j t=
        Complex.exp (clock t*((E (x+t • (y-x)) (σ j).succ:ℂ)-E (x+t • (y-x)) 0)) := by
  intro E a hx hxy
  let line (t : ℝ) := x+t • (y-x)
  have h0 : line 0=x := by simp [line]
  have h1 : line 1=y := by simp [line]
  have hs : x∈simpleEnsembleLocus hP := h0 ▸ hseg 0 (left_mem_Icc.mpr zero_le_one)
  choose b hb hab hreal using line_energy_germ hP x (y-x) hs
  let g (i : Fin (d+1)) (z : ℂ) := b i.succ z-b 0 z
  let F (i : Fin (d+1)) (t : ℝ) := (E (line t) i.succ:ℂ)-(E (line t) 0:ℂ)
  have hg (i) : AnalyticAt ℂ (g i) 0 := (hb i.succ).sub (hb 0)
  have hline (t : ℝ) : AnalyticAt ℝ line t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hF (i) : AnalyticOnNhd ℝ (F i) (Icc 0 1) := by
    intro t ht
    have hE (j : Fin (d+2)) : AnalyticAt ℝ (fun u => (E (line u) j:ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_sortedEnsembleSpectrum hP (hseg t ht) j).comp (f:=line) (hline t))
    exact (hE i.succ).sub (hE 0)
  have hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i t=F i t := by
    filter_upwards [Filter.eventually_all.mpr hreal] with t ht i
    exact congrArg₂ (·-·) (ht i.succ) (ht 0)
  let u (i : Fin (d+1)) := ofMero (g i) (hg i).meromorphicAt
  have hu (i) : u i∈curveField := by
    have hsub := curveField.sub_mem (mem_algebraicClosure_iff.mpr (hab i.succ))
      (mem_algebraicClosure_iff.mpr (hab 0))
    rw [ofMero_sub] at hsub
    exact hsub
  have charge (m : Fin (d+1) → ℤ) (t : ℝ) : (∑ i, (m i:ℂ)*F i t)=(a (line t) m:ℂ) := by
    simp only [a,F,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_intCast]
  have hn (m : Fin (d+1) → ℤ) (hm : m≠0) : (∑ i, m i • u i)≠0 := by
    apply nonzero_charge_germ g F hg hF hr m
    rw [charge,h0]
    exact_mod_cast hx m hm
  have hrat (m l : Fin (d+1) → ℤ) (j : Fin (d+1)) (hm : m j≠0) (hl : l j=0) (hln : l≠0) :=
    no_proportional_germs g F hg hF hr m l (by
      simp only [charge,h0,h1,←Complex.ofReal_mul,ne_eq,Complex.ofReal_inj]
      exact hxy m l j hm hl hln)
  let τ := ofMero clock hc.meromorphicAt
  have ht : τ≠0 := by
    intro h
    have hne := (ofMero_eq_zero_iff hc.meromorphicAt).mp h
    exact hc0 ((hc.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hne).self_of_nhds
  let f (i : Fin (d+1)) (z : ℂ) := clock z*g i z
  have hf (i) : AnalyticAt ℂ (f i) 0 := hc.mul (hg i)
  obtain ⟨σ,hi⟩ := retimed_line_phases hd u hu hn hrat τ ht f hf (fun _ => (ofMero_mul ..).symm)
  refine ⟨σ,fun j z => Complex.exp (f (σ j) z),fun j => (hf (σ j)).cexp,hi,?_⟩
  filter_upwards [hr] with t h j
  exact congrArg (fun v => Complex.exp (clock t*v)) (h (σ j))

#print axioms physical_line_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
