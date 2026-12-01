import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.PhaseSubfamily
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.SegmentRelations

/-! # Full phase independence on an algebraic clock with no constant integral action -/

open Set Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases
open private dimension_one from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.GermPhases
noncomputable section

/-- An algebraic clock costs no transcendence degree on a line. If every
nonzero integral action changes between its endpoints, all relative phases
are independent over the algebraic functions of the line coordinate. -/
theorem full_line_phases {n : ℕ} (j : Fin n) (f : Fin n → ℂ → ℂ)
    (F : Fin n → ℝ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1))
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t=F i t)
    (ha : ∀ i, ofMero (f i) (hf i).meromorphicAt ∈ curveField)
    (hd : ∀ m : Fin n → ℤ, m≠0 → (∑ i, (m i:ℂ)*F i 0)≠∑ i, (m i:ℂ)*F i 1) :
    AlgebraicIndependent curveField (fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt) := by
  let y (i : Fin n) := ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt
  have hind (m : Fin n → ℤ) (h : ∃ c : ℂ, algebraMap ℂ MeroGerm c=∑ i, m i • ofMero (f i) (hf i).meromorphicAt) :
      m=0 := by
    by_contra hn
    obtain ⟨c,hc⟩ := h
    let g (z : ℂ) := ∑ i, (m i:ℂ)*f i z
    have hg : AnalyticAt ℂ g 0 := analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hf i)
    have he : ofMero g hg.meromorphicAt=algebraMap ℂ MeroGerm c := by
      rw [hc,←sum_germs (fun i z => (m i:ℂ)*f i z)
        (fun i => (analyticAt_const.mul (hf i)).meromorphicAt) hg.meromorphicAt]
      apply sum_congr rfl
      intro i _
      rw [zsmul_eq_mul,←map_intCast (algebraMap ℂ MeroGerm),algebraMap_complex_meroGerm,ofMero_mul]
      rfl
    rw [algebraMap_complex_meroGerm,ofMero_eq_iff] at he

    exact nonconstant_of_segment (F:=fun t => ∑ i, (m i:ℂ)*F i t) hg
      (fun t ht => analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hF i t ht))
      (hr.mono fun t ht => sum_congr rfl fun i _ => congrArg ((m i:ℂ)*·) (ht i)) (hd m hn) c he
  have he := independent_phase_subfamily j f hf curveField (b:=1) (by simpa using dimension_one.le) hind ha
  change ∃ σ : Fin n → Fin n, AlgebraicIndependent curveField (y ∘ σ) at he
  obtain ⟨σ,hσ⟩ := he
  have hin : Function.Injective σ := fun i k h => hσ.injective (congrArg y h)
  let e := Equiv.ofBijective σ ⟨hin,Finite.injective_iff_surjective.mp hin⟩
  exact (algebraicIndependent_equiv e).mp hσ

/-- The same criterion on any nonempty finite set of energy labels. -/
theorem full_line_phases_on {I : Type*} [Fintype I] (j : I) (f : I → ℂ → ℂ)
    (F : I → ℝ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1)) (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t=F i t)
    (ha : ∀ i, ofMero (f i) (hf i).meromorphicAt ∈ curveField)
    (hd : ∀ m : I → ℤ, m≠0 → (∑ i, (m i:ℂ)*F i 0)≠∑ i, (m i:ℂ)*F i 1) :
    AlgebraicIndependent curveField (fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt) := by
  let e := (Fintype.equivFin I).symm
  apply (algebraicIndependent_equiv e).mp
  apply full_line_phases (e.symm j) (f ∘ e) (F ∘ e) (fun i => hf (e i)) (fun i => hF (e i))
    (hr.mono fun _ h i => h (e i)) (fun i => ha (e i))
  intro m hm
  have hn : m ∘ e.symm≠0 := by
    intro h
    apply hm
    funext i
    simpa only [Function.comp_apply,e.symm_apply_apply,Pi.zero_apply] using congrFun h (e i)
  have hs (t : ℝ) : (∑ i, ((m ∘ e.symm) i:ℂ)*F i t)=∑ i, (m i:ℂ)*(F ∘ e) i t := by
    rw [←Equiv.sum_comp e (fun i => ((m ∘ e.symm) i:ℂ)*F i t)]
    simp only [Function.comp_apply,e.symm_apply_apply]
  simpa only [hs] using hd (m ∘ e.symm) hn

#print axioms full_line_phases_on
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
