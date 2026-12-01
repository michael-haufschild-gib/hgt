import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.RatioRigidity
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.LocalZeros

/-! # A mixed resonance clock gives no atoms for any balanced action -/

open Set Matrix MeasureTheory Finset Metric
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

abbrev Levels (k : ℕ) := Fin (2^(k+3))
abbrev Couplings (k : ℕ) := Fin (Fintype.card (ChainLabel (k+3))) → ℝ

/-- The energy read by an integer row on a frozen prefix in sorted energy coordinates. -/
def rowValue {k : ℕ} (m : Levels k → ℤ) (x : Couplings k) : ℝ :=
  reading (fun j => (m j:ℝ)) (sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x)

/-- The regular parameter domain for a candidate two-denominator clock. -/
def regularRows {k : ℕ} (a b : Levels k → ℤ) : Set (Couplings k) :=
  {x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) | rowValue a x≠0 ∧ rowValue b x≠0}

theorem row_analytic {k : ℕ} (a : Levels k → ℤ) {x : Couplings k}
    (hx : x∈simpleEnsembleLocus (chainPauliFin_isHermitian (k+3))) : AnalyticAt ℝ (rowValue a) x := by
  change AnalyticAt ℝ (fun y => ∑ i, (a i:ℝ)*sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) y i) x
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (analyticAt_sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) hx i)

theorem isOpen_regularRows {k : ℕ} (a b : Levels k → ℤ) : IsOpen (regularRows a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.Eventually.and ((isOpen_simpleEnsembleLocus _).mem_nhds hx.1)
    (((row_analytic a hx.1).continuousAt.eventually_ne hx.2.1).and
      ((row_analytic b hx.1).continuousAt.eventually_ne hx.2.2))

/-- Candidate crossing time in turns, obtained by subtracting a resonant
elapsed time from the winding time of the genuine closing pair. -/
def mixedClock {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (x : Couplings k) : ℝ :=
  ((q:ℝ)+SharpOccupation.physicalArc (1/10))/rowValue a x-(l:ℝ)/rowValue b x

theorem mixedClock_analytic {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) {x : Couplings k}
    (hx : x∈regularRows a b) : AnalyticAt ℝ (mixedClock a b q l) x :=
  (analyticAt_const.div (row_analytic a hx.1) hx.2.1).sub (analyticAt_const.div (row_analytic b hx.1) hx.2.2)

/-- Every nonzero balanced integral action at a candidate mixed clock has
an atomless value on its regular domain whenever the two denominator rows
are nonparallel. The windings may be any integers with nonzero second winding. -/
theorem mixed_clock_level_null {k : ℕ} (a b w : Levels k → ℤ) (q l : ℤ) (hl : l≠0)
    (ha : ∑ i, a i=0) (hb : ∑ i, b i=0) (hw : ∑ i, w i=0) (hne : w≠0)
    (hd : ¬∃ c : ℝ, ∀ i, (a i:ℝ)=c*(b i:ℝ)) (v : ℝ) :
    volume {x∈regularRows a b | mixedClock a b q l x*rowValue w x=v}=0 := by
  let F (x : Couplings k) := mixedClock a b q l x*rowValue w x
  let G (x : Couplings k) : ℂ := (F x-v:ℝ)
  apply measure_mono_null (t:={x∈regularRows a b | G x=0}) (fun x hx => ⟨hx.1,by
    change ((F x-v:ℝ):ℂ)=0
    rw [show F x=v from hx.2,sub_self,Complex.ofReal_zero]⟩)
  apply analytic_zero_null (isOpen_regularRows a b)
  · intro x hx
    exact (Complex.ofRealCLM.analyticAt _).comp (((mixedClock_analytic a b q l hx).mul
      (row_analytic w hx.1)).sub analyticAt_const)
  intro x _ r hr hball
  by_contra! hzero
  have he (y) (hy : y∈ball x r) : F y=v := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (hzero y hy))
  obtain ⟨c,d,hc,hd'⟩ := mixed_action_rigidity k w a b hw ha hb q l hl (ball x r)
    isOpen_ball (nonempty_ball.mpr hr) (fun _ hy => (hball hy).1) (fun y hy => (hball hy).2) v (by
      intro y hy
      change _*(rowValue w y/rowValue a y)-_*(rowValue w y/rowValue b y)=v
      rw [←he y hy]
      dsimp only [F,mixedClock]
      ring)
  have hc' : c≠0 := by
    intro h
    apply hne
    funext j
    exact_mod_cast (show (w j:ℝ)=0 by rw [hc j,h,zero_mul])
  apply hd
  refine ⟨d/c,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hc',mul_comm _ c,←hc,←hd']

#print axioms mixed_clock_level_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
