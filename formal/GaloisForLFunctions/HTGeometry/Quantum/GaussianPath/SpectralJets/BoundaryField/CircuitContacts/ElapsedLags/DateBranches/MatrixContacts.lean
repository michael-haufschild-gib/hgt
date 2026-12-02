import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.AnalyticGraphs
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EigenlineSignals.AnalyticSignal

/-! # Analytic graphs of finite-budget contacts in a matrix family -/

open Set Filter Topology MeasureTheory Matrix Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open PhaseBoundary.FiniteCertificates
open private contact_closure from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

private theorem analytic_entry_test {N : ℕ} (U : ℝ×ℝ→Reg N) (p : EntryPolynomial N ℚ)
    {x : ℝ×ℝ} (hx : AnalyticAt ℝ U x) :
    AnalyticAt ℝ (fun z => entryEval (Rat.castHom ℝ) (U z) p) x := by
  have hc (i : (Fin N→Bool) × (Fin N→Bool) × Bool) :
      AnalyticAt ℝ (fun z => entryEval (Rat.castHom ℝ) (U z) (MvPolynomial.X i)) x := by
    obtain ⟨i,j,b⟩ := i
    let e : Reg N →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L := e.mkContinuous 1 fun M => (norm_entry_le_l2_opNorm M i j).trans_eq (one_mul ‖M‖).symm
    have hij : AnalyticAt ℝ (fun z => U z i j) x := (L.analyticAt _).comp (f:=U) hx
    cases b
    · simpa only [entryEval,MvPolynomial.eval₂Hom_X',Bool.false_eq_true,if_false,Function.comp_def,Complex.reCLM_apply] using
        (Complex.reCLM.analyticAt _).comp (f:=fun z => U z i j) hij
    · simpa only [entryEval,MvPolynomial.eval₂Hom_X',if_true,Function.comp_def,Complex.imCLM_apply] using
        (Complex.imCLM.analyticAt _).comp (f:=fun z => U z i j) hij
  induction p using MvPolynomial.induction_on with
  | C q => simpa only [entryEval,MvPolynomial.eval₂Hom_C] using
      (show AnalyticAt ℝ (fun _ : ℝ×ℝ => (Rat.castHom ℝ) q) x from analyticAt_const)
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,Pi.mul_def] using hp.mul (hc i)

/-- For every budget and positive rational height, a contact preceded by
strict separation from that height lies on one of countably many graphs.
The same family works for all field settings and all rational heights. -/
theorem matrix_contact_graphs {N : ℕ} (U : ℝ×ℝ→Reg N) (hU : ∀ x, AnalyticAt ℝ U x) :
    ∃ G : Set (ℝ→ℝ), G.Countable ∧ ∀ (y : ℝ) (s : ℕ) (r : ℚ) (a v : ℝ),
      let d (t : ℝ) := infDist (U (y,t)) (phaseCircuitMatrixImageAtMost N s)
      a<v → 0<(r:ℝ) → d v=(r:ℝ) → (∀ t∈Ioo a v, d t≠(r:ℝ)) →
        ∃ g∈G, AnalyticAt ℝ g y ∧ g y=v := by
  let f (p : EntryPolynomial N ℚ) (x : ℝ×ℝ) := entryEval (Rat.castHom ℝ) (U x) p
  letI : Countable (EntryPolynomial N ℚ) := AddMonoidAlgebra.coeff_injective.countable
  choose G hG hg using fun p => finite_order_time_graphs (f p)
  refine ⟨⋃ p, G p,countable_iUnion hG,?_⟩
  intro y s r a v d hav hr hv hpre
  have hc : Continuous (fun t : ℝ => U (y,t)) := continuous_iff_continuousAt.mpr fun t =>
    ((hU (y,t)).comp (f:=fun u : ℝ => (y,u)) (analyticAt_const.prod analyticAt_id)).continuousAt
  obtain ⟨F,hF,hroot⟩ := matrix_level_equations (Rat.castHom ℝ) (fun t => U (y,t)) hc s r
  obtain ⟨p,hp,hpv⟩ := hroot v hv (contact_closure ((continuous_infDist_pt _).comp hc) hav hr hv hpre)
  obtain ⟨u,hu⟩ := hF p hp
  have htime : AnalyticOnNhd ℝ (fun t => f p (y,t)) univ := fun t _ =>
    (analytic_entry_test U p (hU (y,t))).comp (f:=fun z : ℝ => (y,z)) (analyticAt_const.prod analyticAt_id)
  have hnon : ∃ᶠ t in 𝓝 v, f p (y,t)≠0 := by
    by_contra hn
    have he : (fun t => f p (y,t)) =ᶠ[𝓝 v] fun _ => 0 := by
      change ∀ᶠ t in 𝓝 v, f p (y,t)=0
      simpa only [not_frequently,not_not] using hn
    exact hu (htime.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ v) he (mem_univ u))
  obtain ⟨g,hg',ha,hv'⟩ := hg p y v (analytic_entry_test U p (hU _)) hpv hnon
  exact ⟨g,mem_iUnion.mpr ⟨p,hg'⟩,ha,hv'⟩

/-- The exponential of a linearly perturbed generator is jointly analytic
in the perturbation and the observation date. -/
theorem analytic_pencil_evolution {N : ℕ} (A B : Reg N) (x : ℝ×ℝ) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => unitaryEvolution (A+(z.1:ℂ) • B) z.2) x := by
  letI : CStarAlgebra (Reg N) := {}
  letI : NormedAlgebra ℚ (Reg N) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hy : AnalyticAt ℝ (fun z : ℝ×ℝ => (z.1:ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp (f:=Prod.fst) analyticAt_fst
  have hA : AnalyticAt ℝ (fun z : ℝ×ℝ => A+(z.1:ℂ) • B) x := analyticAt_const.add (hy.smul analyticAt_const)
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp
    (f:=fun z : ℝ×ℝ => z.2 • ((-Complex.I) • (A+(z.1:ℂ) • B)))
    (analyticAt_snd.smul ((analyticAt_const (v := -Complex.I)).smul hA))

#print axioms matrix_contact_graphs
#print axioms analytic_pencil_evolution
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
