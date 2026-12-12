import GaloisForLFunctions.HTGeometry.StateFieldTrdeg
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SampledCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.ClockExtension
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.RealSlice

/-! # Algebraic functions on an inverse chart

At almost every new coordinate tuple, a polynomial relation
over those coordinates persists as an identity on the chart.
A line in the new coordinates therefore gives algebraic germs,
even though the original variables move on a curved set. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
open private ae_coordinates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SampledCoordinates
open private liftParameters specialize_lift from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField

/-- Exchanging a full set of independent coordinates preserves
algebraicity, even when the forward map has multiple sheets. -/
theorem exchange (F : Type) [Field F] [Algebra F ℂ] (v w : Fields r)
    (hw : AlgebraicIndependent F (fun i => (w i:ℂ)))
    (ha : ∀ i, IsAlgebraic (sampledField F v) (w i:ℂ))
    {z : ℂ} (hz : IsAlgebraic (sampledField F v) z) :
    IsAlgebraic (sampledField F w) z := by
  by_contra ht
  let u := fun _ : Unit => z
  let W := fun i => (w i:ℂ)
  have hu : AlgebraicIndependent (sampledField F w) u :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hi : AlgebraicIndependent F (Sum.elim u W) :=
    (algebraicIndependent_sumElim_intermediateField_iff W u).mpr ⟨hw,hu⟩
  let L := (algebraicClosure (sampledField F v) ℂ).restrictScalars F
  have hm (j : Unit ⊕ Fin r) : Sum.elim u W j ∈ L := by
    rcases j with _|i
    · exact mem_algebraicClosure_iff.mpr hz
    · exact mem_algebraicClosure_iff.mpr (ha i)
  let e (j : Unit ⊕ Fin r) : L := ⟨Sum.elim u W j,hm j⟩
  have he : AlgebraicIndependent F e := AlgebraicIndependent.of_comp L.val hi
  have hb := he.cardinalMk_le_trdeg.trans
    (trdeg_algebraicClosure_adjoin_range_le (K:=F) (fun i => (v i:ℂ)))
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_unit,Nat.cast_le] at hb
  omega

theorem complex_germ (f : Fields n → ℂ) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ f x → f x=0 → ∀ᶠ y in 𝓝 x, f y=0 := by
  filter_upwards [ae_germ (fun y => (f y).re),ae_germ (fun y => (f y).im)] with x hr hi ha hz
  filter_upwards [hr ((Complex.reCLM.analyticAt _).comp ha) (by rw [hz]; rfl),
    hi ((Complex.imCLM.analyticAt _).comp ha) (by rw [hz]; rfl)] with y hyr hyi
  exact Complex.ext hyr hyi

/-- The complex restriction of a real reading is algebraic. -/
def Along (h : Fields n → ℝ) (x d : Fields n) :=
  ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, ofMero g hg.meromorphicAt ∈ curveField ∧
    ∀ᶠ t : ℝ in 𝓝 0, g t=(h (x+t • d):ℂ)

open MvPolynomial in
private theorem analytic_test {h : Fields n → ℝ} {x : Fields n} (hh : AnalyticAt ℝ h x)
    (p : MvPolynomial Unit (MvPolynomial (Fin n) ℂ)) :
    AnalyticAt ℝ (fun y => p.eval₂ (couplingEval y) (fun _ => (h y:ℂ))) x := by
  have hc (c : MvPolynomial (Fin n) ℂ) :
      AnalyticAt ℝ (fun y => couplingEval y c) x := by
    induction c using MvPolynomial.induction_on with
    | C z => simp only [couplingEval,eval_C]; exact analyticAt_const
    | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
    | mul_X p i hp =>
      have hi : AnalyticAt ℝ (fun y : Fields n => (y i:ℂ)) x :=
        (Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt _)
      simpa only [map_mul,couplingEval,eval_X,Pi.mul_def] using hp.mul hi
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using hc c
  | add p q hp hq => simpa only [eval₂_add,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℝ (fun y => (h y:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp hh
    simpa only [eval₂_mul,eval₂_X,Pi.mul_def] using hp.mul hi

theorem along_of_equation {h : Fields n → ℝ} {x : Fields n} (hh : AnalyticAt ℝ h x)
    (p : MvPolynomial Unit (MvPolynomial (Fin n) ℂ))
    (hp : p.map (couplingEval x) ≠ 0)
    (hz : ∀ᶠ y in 𝓝 x, p.eval₂ (couplingEval y) (fun _ => (h y:ℂ))=0)
    (d : Fields n) : Along h x d := by
  let L (t : ℝ) := x+t • d
  have hL : AnalyticAt ℝ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 : L 0=x := by simp [L]
  obtain ⟨g,hg,hr⟩ := holomorphic_clock (hh.comp_of_eq hL h0)
  refine ⟨g,hg,?_,hr⟩
  by_contra hn
  have ht : Transcendental (RatFunc ℂ) (ofMero g hg.meromorphicAt) :=
    fun a => hn (mem_algebraicClosure_iff.mpr a)
  have hi : AlgebraicIndependent curveField (fun _ : Unit => ofMero g hg.meromorphicAt) :=
    algebraicIndependent_unique_type_iff.mpr (ht.extendScalars (algebraicClosure (RatFunc ℂ) MeroGerm))
  have hit := coupling_test_frequently x (d+x) (fun _ : Unit => g) (fun _ => hg) hi p hp
  rw [add_sub_cancel_right] at hit
  have hl : Tendsto L (𝓝 0) (𝓝 x) := h0 ▸ hL.continuousAt.tendsto
  obtain ⟨t,ht',hg',hz'⟩ := (hit.and_eventually (hr.and (hl hz))).exists
  apply ht'
  change p.eval₂ (couplingEval (L t)) (fun _ : Unit => g t)=0
  change g (t:ℂ)=(h (L t):ℂ) at hg'
  rw [hg']
  exact hz'

theorem ae_along (F : Type) [Field F] [Algebra F ℂ] [Countable F] (h : Fields n → ℝ) :
    ∀ᵐ w ∂volume, AnalyticAt ℝ h w → IsAlgebraic (sampledField F w) (h w:ℂ) →
      ∀ d, Along h w d := by
  let P := MvPolynomial Unit (MvPolynomial (Fin n) F)
  letI : Countable (MvPolynomial (Fin n) F) := AddMonoidAlgebra.coeff_injective.countable
  letI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let G (p : P) (y : Fields n) :=
    (p.map (liftParameters F n)).eval₂ (couplingEval y) (fun _ => (h y:ℂ))
  filter_upwards [ae_all_iff.mpr fun p => complex_germ (G p)] with w hw ha hz
  let φ := (MvPolynomial.aeval (R:=F) (fun i => (w i:ℂ))).toRingHom
  obtain ⟨p,hp,hz'⟩ : ∃ p : P, p.map φ ≠ 0 ∧ p.eval₂ φ (fun _ => (h w:ℂ))=0 := by
    by_contra! he
    have hi := independent_of_sampled_tests F w (fun _ : Unit => (h w:ℂ)) (fun p hp => he p hp)
    exact (algebraicIndependent_unique_type_iff.mp hi) hz
  apply along_of_equation ha (p.map (liftParameters F n))
  · rwa [MvPolynomial.map_map,specialize_lift]
  · apply hw p (analytic_test ha _)
    unfold G
    rwa [MvPolynomial.eval₂_map,specialize_lift]

/-- On an inverse chart the algebraicity test can instead use the
original coordinates v, even when these depend on the point w. -/
theorem ae_restricted (F : Type) [Field F] [Algebra F ℂ] [Countable F]
    (h : Fields n → ℝ) :
    ∀ᵐ w ∂volume, ∀ v : Fields n, (∀ i, IsAlgebraic (sampledField F v) (w i:ℂ)) →
      AnalyticAt ℝ h w → IsAlgebraic (sampledField F v) (h w:ℂ) → ∀ d, Along h w d := by
  filter_upwards [ae_coordinates F n,ae_along F h] with w hw hh v ha hf hz
  exact hh hf (exchange F v w hw ha hz)

variable {J : Type} [Fintype J]

private theorem split {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {a b : ℝ → ℝ} (ha : ∀ᶠ t : ℝ in 𝓝 0, f t = (a t:ℂ))
    (hb : ∀ᶠ t : ℝ in 𝓝 0, g t = (b t:ℂ)) (hd : deriv (fun t => a t-b t) 0 ≠ 0)
    (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    ¬ ((fun t => c*f t-c*g t) =ᶠ[𝓝[≠] 0] fun _ => z) := by
  intro he
  have hfg : AnalyticAt ℂ (fun t => c*f t-c*g t) 0 :=
    (analyticAt_const.mul hf).sub (analyticAt_const.mul hg)
  have h := (hfg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp he
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have href : ∀ᶠ t : ℝ in 𝓝 0, c*((a t-b t:ℝ):ℂ) = z := by
    filter_upwards [ha,hb,h.comp_tendsto ht] with t h₁ h₂ h₃
    rw [Complex.ofReal_sub,←h₁,←h₂,mul_sub]
    exact h₃
  have hh : (fun t => a t-b t) =ᶠ[𝓝 0] fun _ => a 0-b 0 :=
    href.mono fun _ h => Complex.ofReal_injective
      (mul_left_cancel₀ hc (h.trans href.self_of_nhds.symm))
  exact hd (hh.deriv_eq.trans (deriv_const ..))

/-- Nonzero differences of first derivatives suffice on the curved
fiber. The amplitudes may vary algebraically along it. -/
theorem curve_sum {x d : Fields n} {a b : J → Fields n → ℝ}
    (ha : ∀ j, Along (a j) x d) (hb : ∀ j, Along (b j) x d)
    (hd : ∀ i j, i ≠ j → deriv (fun t : ℝ => b i (x+t • d)-b j (x+t • d)) 0 ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, ∑ j, (a j (x+t • d):ℂ)*Complex.exp (c*(b j (x+t • d):ℂ))=0) :
    ∀ j, a j x=0 := by
  choose g hg hg' hga using ha
  choose f hf hf' hfb using hb
  let F (j : J) (z : ℂ) := c*f j z
  have hF (j) : AnalyticAt ℂ (F j) 0 := analyticAt_const.mul (hf j)
  have hal (j) : IsAlgebraic (RatFunc ℂ) (ofMero (F j) (hF j).meromorphicAt) := by
    have hh := curveField.mul_mem (curveField.algebraMap_mem c) (hf' j)
    rw [algebraMap_complex_meroGerm,ofMero_mul] at hh
    exact mem_algebraicClosure_iff.mp hh
  let A (j) : curveField := ⟨ofMero (g j) (hg j).meromorphicAt,hg' j⟩
  let G (j : J) (z : ℂ) := g j z*Complex.exp (F j z)
  have hG (j : J) : AnalyticAt ℂ (G j) 0 := (hg j).mul (hF j).cexp
  have hs : AnalyticAt ℂ (fun z => ∑ j, G j z) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => hG j
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∑ j, G j t=0 := by
    filter_upwards [hz,Filter.eventually_all.mpr hga,Filter.eventually_all.mpr hfb] with t ht h1 h2
    simp only [G,F,h1,h2,ht]
  have he := AnalyticAt.eventuallyEq_zero_of_eventually_ofReal_eq_zero hs ht
  have hz' : ∑ j, (A j:MeroGerm)*ofMero (fun z => Complex.exp (F j z))
      (hF j).cexp.meromorphicAt=0 := by
    have heq (j) : (A j:MeroGerm)*ofMero (fun z => Complex.exp (F j z))
        (hF j).cexp.meromorphicAt=ofMero (G j) (hG j).meromorphicAt :=
      ofMero_mul (hg j).meromorphicAt (hF j).cexp.meromorphicAt
    simp_rw [heq]
    rw [sum_germs G _ hs.meromorphicAt,ofMero_eq_zero_iff]
    exact he.filter_mono nhdsWithin_le_nhds
  have hall := algebraic_action_exponentials F hF hal
    (fun i j hij => split (hf i) (hf j) (hfb i) (hfb j) (hd i j hij) c hc) A hz'
  intro j
  have hj : ofMero (g j) (hg j).meromorphicAt=0 := congrArg Subtype.val (hall j)
  have hje : g j =ᶠ[𝓝 0] fun _ => (0:ℂ) :=
    ((hg j).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
      ((ofMero_eq_zero_iff _).mp hj)
  have h0 : g j 0=(a j x:ℂ) := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using (hga j).self_of_nhds
  exact Complex.ofReal_eq_zero.mp (h0.symm.trans hje.eq_of_nhds)

#print axioms curve_sum
#print axioms exchange
#print axioms ae_restricted
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
