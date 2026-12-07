import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.LinearReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.MatrixContacts

/-! # Both endpoints of a positive physical excursion on a coefficient circle -/

open MeasureTheory Set Real Matrix Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
open SpectralJets.BoundaryField.CircuitContacts PrecisionReturns PhaseBoundary.FiniteCertificates
open private numberedGenerator_smul from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.WindowEvent
open private crossingTimes from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin
open private first_crossing from GaloisForLFunctions.HTGeometry.Quantum.FirstCircuitSaturationBoundary
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

private theorem analytic_circle_evolution (n : ℕ) (p : (PrefixIndex n→ℝ) × (PrefixIndex n→ℝ))
    (x : ℝ×ℝ) : AnalyticAt ℝ
      (fun z : ℝ×ℝ => unitaryEvolution (numberedGenerator n (reading z.1 p)) z.2) x := by
  letI : CStarAlgebra (Reg (n+2)) := {}
  letI : NormedAlgebra ℚ (Reg (n+2)) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hadd (v w : PrefixIndex n → ℝ) :
      numberedGenerator n (v+w)=numberedGenerator n v+numberedGenerator n w := by
    simp only [numberedGenerator,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
  simp only [reading,hadd,numberedGenerator_smul]
  have hcos : AnalyticAt ℝ (fun z : ℝ×ℝ => (cos z.1 : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp (f:=fun z : ℝ×ℝ => cos z.1)
      (Real.analyticAt_cos.comp (f:=Prod.fst) analyticAt_fst)
  have hsin : AnalyticAt ℝ (fun z : ℝ×ℝ => (sin z.1 : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp (f:=fun z : ℝ×ℝ => sin z.1)
      (Real.analyticAt_sin.comp (f:=Prod.fst) analyticAt_fst)
  have hH := (hcos.smul (analyticAt_const (v:=numberedGenerator n p.1))).add
    (hsin.smul (analyticAt_const (v:=numberedGenerator n p.2)))
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp
    (analyticAt_snd.smul ((analyticAt_const (v := -Complex.I)).smul hH))

private theorem distance_at_zero (n j : ℕ) (x : PrefixIndex n→ℝ) : pathGateDistance n j x 0=0 := by
  rw [pathGateDistance,unitaryEvolution,zero_smul,NormedSpace.exp_zero]
  apply infDist_zero_of_mem
  exact mem_phaseCircuitMatrixImageAtMost_iff.mpr
    ⟨1,norm_one,TwoQubitCircuit.one _,Nat.zero_le _,by rw [TwoQubitCircuit.one_eval,one_smul]; rfl⟩

/-- A positive elapsed wait forces an attained first crossing. If the
threshold is never reached, the clock starts at the affordable identity. -/
private theorem crossing_contact {n j s : ℕ} {x : PrefixIndex n→ℝ} (h : 0<crossingWait n j s x) :
    let σ := crossingOrigin n j (9/80) x
    0<σ ∧ pathGateDistance n j x σ=9/80 ∧ ∀ t∈Ico 0 σ, pathGateDistance n j x t<9/80 := by
  intro σ
  have hn : (crossingTimes n j (9/80) x).Nonempty := by
    by_contra he
    have hz : crossingOrigin n j (9/80) x=0 := by
      rw [crossingOrigin,not_nonempty_iff_eq_empty.mp he,Real.sInf_empty]
    apply h.not_ge ((crossingWait_le_iff n j s x 0).mpr ?_)
    exact ⟨0,by simp [hz],by rw [distance_at_zero]; norm_num⟩
  change ∃ v : ℝ, 0≤v ∧ 9/80≤pathGateDistance n j x v at hn
  have hc : Continuous (pathGateDistance n j x) :=
    (continuous_distance n j).comp (f:=fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id)
  have hstart (t : ℝ) (ht : t∈Icc 0 0) : pathGateDistance n j x t<9/80 := by
    rw [le_antisymm ht.2 ht.1,distance_at_zero]; norm_num
  obtain ⟨t,ht,he,hpre⟩ := first_crossing (pathGateDistance n j x) hc (9/80) 0 le_rfl hstart hn
  have heq : σ=t := crossingOrigin_eq_of_first (n:=n) (j:=j) (x:=x) ht.le he hpre
  exact heq.symm ▸ ⟨ht,he,hpre⟩

/-- For all physical budgets, every positive first wait is the difference
of two locally analytic dates drawn from a common countable family. -/
theorem elapsed_contact_graphs (n : ℕ) (p : (PrefixIndex n→ℝ) × (PrefixIndex n→ℝ)) :
    ∃ G : Set (ℝ→ℝ), G.Countable ∧ ∀ (u : ℝ) (j s : ℕ),
      0<crossingWait n j s (reading u p) → ∃ f∈G, ∃ g∈G,
        AnalyticAt ℝ f u ∧ AnalyticAt ℝ g u ∧ f u-g u=crossingWait n j s (reading u p) := by
  let U (z : ℝ×ℝ) := unitaryEvolution (numberedGenerator n (reading z.1 p)) z.2
  obtain ⟨G,hG,hgraph⟩ := matrix_contact_graphs U (analytic_circle_evolution n p)
  refine ⟨G,hG,?_⟩
  intro u j s h
  let x := reading u p
  let H := prefixGenerator n x
  let σ := crossingOrigin n j (9/80) x
  obtain ⟨hpos,he,hpre⟩ := crossing_contact h
  have graph (b : ℕ) (r : ℚ) (a v : ℝ) (hav : a<v) (hr : 0<(r:ℝ))
      (hv : pathGateDistance n b x v=(r:ℝ)) (hp : ∀ t∈Ioo a v, pathGateDistance n b x t≠(r:ℝ)) :
      ∃ f∈G, AnalyticAt ℝ f u ∧ f u=v := hgraph u b r a v hav hr hv hp
  obtain ⟨g,hg,hga,hgσ⟩ := graph j (9/80) 0 σ hpos (by norm_num) (by simpa using he)
    (fun t ht => by simpa using (hpre t ⟨ht.1.le,ht.2⟩).ne)
  have hout : 1/10<orbitCircuitDistance H s σ := by
    by_contra! hd
    exact h.not_ge ((crossingWait_le_iff n j s x 0).mpr ⟨σ,⟨le_rfl,by simp [σ]⟩,hd⟩)
  obtain ⟨ha,hv,hp⟩ := firstVisit_left_contact H s σ (by norm_num : (0:ℝ)<1/10) hout
  change pathGateDistance n s x (firstVisit H σ s (1/10))=1/10 at hv
  change ∀ t∈Ioo σ (firstVisit H σ s (1/10)), 1/10<pathGateDistance n s x t at hp
  obtain ⟨f,hf,hfa,hfv⟩ := graph s (1/10) σ _ ha (by norm_num) (by simpa using hv)
    (fun t ht => by simpa using (hp t ht).ne')
  exact ⟨f,hf,g,hg,hfa,hga,by rw [hfv,hgσ]; rfl⟩

#print axioms elapsed_contact_graphs
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
