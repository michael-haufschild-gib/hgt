import GaloisForLFunctions.HTGeometry.StateFieldTrdeg
import GaloisForLFunctions.HTGeometry.BigradedCorank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SampledCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.ClockExtension
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.RealSlice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

private theorem analytic_test {h : Fields n → ℝ} {x : Fields n} (hh : AnalyticAt ℝ h x)
    (p : MvPolynomial Unit (MvPolynomial (Fin n) ℂ)) :
    AnalyticAt ℝ (fun y => p.eval₂ (couplingEval y) (fun _ => (h y:ℂ))) x := by
  have hc (c : MvPolynomial (Fin n) ℂ) :
      AnalyticAt ℝ (fun y => couplingEval y c) x := by
    induction c using MvPolynomial.induction_on with
    | C z => simp only [couplingEval,MvPolynomial.eval_C]; exact analyticAt_const
    | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
    | mul_X p i hp =>
      have hi : AnalyticAt ℝ (fun y : Fields n => (y i:ℂ)) x :=
        (Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).analyticAt _)
      simpa only [map_mul,couplingEval,MvPolynomial.eval_X,Pi.mul_def] using hp.mul hi
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂_C] using hc c
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℝ (fun y => (h y:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp hh
    simpa only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Pi.mul_def] using hp.mul hi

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

/-! ## A date replacing one local coordinate

A null test on a differentiable record forces a Jacobian minor to
vanish. At analytic points the minor must then vanish locally, up
to a null exceptional set. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
variable (B : Fields r →L[ℝ] Fields n) (Y : Fields n → Fields r)

/-- Rank on a fixed plane of couplings. -/
def Regular (x : Fields n) := Function.Injective ((fderiv ℝ Y x).comp B)

private def minor (x : Fields n) :=
  (LinearMap.toMatrix' ((fderiv ℝ Y x).comp B).toLinearMap).det

theorem regular_iff (x : Fields n) : Regular B Y x ↔ minor B Y x ≠ 0 := by
  let A := ((fderiv ℝ Y x).comp B).toLinearMap
  have he : (LinearMap.toMatrix' A).mulVec = A := by
    funext y
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [minor,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
    ←Matrix.mulVec_injective_iff_isUnit,he]
  rfl

private theorem analytic_minor {x : Fields n} (hy : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (minor B Y) x := by
  let M (u : Fields n) := LinearMap.toMatrix' ((fderiv ℝ Y u).comp B).toLinearMap
  have ha (i j) : AnalyticAt ℝ (fun u => M u i j) x := by
    simp only [M,LinearMap.toMatrix'_apply]
    have h := ((ContinuousLinearMap.apply ℝ (Fields r) (B (Pi.single j 1))).analyticAt _).comp
      hy.fderiv
    exact ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt _).comp h
  have hp (σ : Equiv.Perm (Fin r)) (s : Finset (Fin r)) :
      AnalyticAt ℝ (fun u => ∏ i ∈ s, M u (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (ha (σ i) i).mul ih
  change AnalyticAt ℝ (fun u => (M u).det) x
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (hp σ _)

theorem regular_near {x : Fields n} (hy : AnalyticAt ℝ Y x) (hr : Regular B Y x) :
    ∀ᶠ u in 𝓝 x, Regular B Y u := by
  have h := (analytic_minor B Y hy).continuousAt.eventually_ne ((regular_iff B Y x).mp hr)
  exact h.mono fun u hu => (regular_iff B Y u).mpr hu

theorem ae_regular_or_absent :
    ∀ᵐ x ∂volume, AnalyticAt ℝ Y x → ¬Regular B Y x → ∀ᶠ u in 𝓝 x, ¬Regular B Y u := by
  filter_upwards [ae_germ (minor B Y)] with x hh ha hv
  have hz : minor B Y x=0 := not_ne_iff.mp (mt (regular_iff B Y x).mpr hv)
  exact (hh (analytic_minor B Y ha) hz).mono fun u hu hr => (regular_iff B Y u).mp hr hu

/- A null test may depend on an independent translation in the
measured plane, in particular on all couplings outside that plane. -/
open private extend_strict from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion

private theorem product_haar {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)] :
    Measure.IsAddHaarMeasure (volume : Measure (E × F)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem ae_regular_test {N : Set (Fields n × Fields r)} (hN : volume N=0) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ Y x → Regular B Y x →
      ∀ᵐ v : Fields r ∂volume, (x+B v,Y x) ∉ N := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Fields n × Fields r)) := product_haar
  let F (q : Fields n × Fields r) := (q.1+B q.2,Y q.1)
  let U := {q : Fields n × Fields r | AnalyticAt ℝ Y q.1 ∧ Regular B Y q.1}
  have hn : volume (F ⁻¹' N ∩ U)=0 := by
    apply PathMonodromy.regular_null _ hN
    rintro ⟨x,v⟩ ⟨ha,hr⟩
    exact extend_strict ha.hasStrictFDerivAt hr v
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hn)] with x hx ha hr
  exact hx.mono fun _ h h' => h ⟨h',ha,hr⟩

/-- A reading or the physical date in slot zero. -/
def pack (g : Fields n → ℝ) (h : Fields n → Fields r) (x : Fields n) : Fields (r+1) :=
  Fin.cons (g x) (h x)

theorem analytic_pack {g : Fields n → ℝ} {h : Fields n → Fields r} {x : Fields n}
    (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) : AnalyticAt ℝ (pack g h) x := by
  apply AnalyticAt.pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [pack,Fin.cons_zero] using hg
  | succ i =>
    simp only [pack,Fin.cons_succ]
    exact ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt _).comp hh

variable {g : Fields n → ℝ} {h : Fields n → Fields r} {x : Fields n}

theorem pack_deriv (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) (d : Fields n) :
    fderiv ℝ (pack g h) x d = Fin.cons (fderiv ℝ g x d) (fderiv ℝ h x d) := by
  have hd (i : Fin (r+1)) :
      HasFDerivAt (fun u => pack g h u i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ (pack g h) x)) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+1) => ℝ) i).hasFDerivAt.comp x
      (analytic_pack hg hh).differentiableAt.hasFDerivAt
  funext i
  cases i using Fin.cases with
  | zero =>
    have he := hd 0
    change HasFDerivAt g _ x at he
    rw [Fin.cons_zero]
    exact DFunLike.congr_fun (he.unique hg.differentiableAt.hasFDerivAt) d
  | succ i =>
    have hi := hd i.succ
    simp only [pack,Fin.cons_succ] at hi
    rw [Fin.cons_succ]
    exact DFunLike.congr_fun (hi.unique
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin r => ℝ) i).hasFDerivAt.comp x
        hh.differentiableAt.hasFDerivAt)) d

def direction (r : ℕ) : Fields (r+1) := Pi.single 0 1

private theorem pack_zero (t : ℝ) (v : Fields r) :
    (Fin.cons t v : Fields (r+1))=0 ↔ t=0 ∧ v=0 := by
  constructor
  · intro hh
    constructor
    · simpa only [Fin.cons_zero,Pi.zero_apply] using congrFun hh 0
    · funext i
      simpa only [Fin.cons_succ,Pi.zero_apply] using congrFun hh i.succ
  rintro ⟨rfl,rfl⟩
  funext i
  cases i using Fin.cases <;> simp

variable {u : Fields n → ℝ} {C : Fields (r+1) →L[ℝ] Fields n}

/-- The determinant after replacing the first reading by g is
nonzero precisely when g changes along the remaining direction. -/
theorem exchange_regular {v : Fields (r+1)}
    (hu : AnalyticAt ℝ u x) (hh : AnalyticAt ℝ h x) (hg : AnalyticAt ℝ g x)
    (hr : Regular C (pack u h) x)
    (hv : fderiv ℝ (pack u h) x (C v)=direction r) :
    Regular C (pack g h) x ↔ fderiv ℝ g x (C v) ≠ 0 := by
  rw [pack_deriv hu hh] at hv
  have hv₀ : fderiv ℝ u x (C v)=1 := by
    simpa only [Fin.cons_zero,direction,Pi.single_eq_same] using congrFun hv 0
  have hvh : fderiv ℝ h x (C v)=0 := by
    funext i
    simpa only [Fin.cons_succ,direction,Pi.single_eq_of_ne (Fin.succ_ne_zero i),
      Pi.zero_apply] using congrFun hv i.succ
  have hker (f : Fields n → ℝ) (hf : AnalyticAt ℝ f x) :
      Regular C (pack f h) x ↔ ∀ y, fderiv ℝ f x (C y)=0 → fderiv ℝ h x (C y)=0 → y=0 := by
    rw [Regular,injective_iff_map_eq_zero]
    simp only [ContinuousLinearMap.comp_apply,pack_deriv hf hh,pack_zero,and_imp]
  rw [hker _ hg]
  rw [hker _ hu] at hr
  constructor
  · intro hk hz
    have h0 := hk v hz hvh
    rw [h0,map_zero,map_zero] at hv₀
    exact zero_ne_one hv₀
  intro hn y hy hy'
  let a := fderiv ℝ u x (C y)
  have he : y=a • v := by
    apply sub_eq_zero.mp
    apply hr
    · rw [map_sub,map_smul,map_sub,map_smul,hv₀,smul_eq_mul,mul_one,sub_self]
    · rw [map_sub,map_smul,map_sub,map_smul,hvh,hy',smul_zero,sub_zero]
  rw [he,map_smul,map_smul,smul_eq_mul] at hy
  have ha := (mul_eq_zero.mp hy).resolve_right hn
  rwa [ha,zero_smul] at he

def line (x d : Fields r) (t : ℝ) := x+t • d

theorem line_deriv (x d : Fields r) : HasDerivAt (line x d) d 0 := by
  have he := ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  rw [one_smul] at he
  exact he

/-- Differentiating the inverse chart along its first axis tests
every possible replacement of the first reading. -/
theorem inverse_axis {p : Fields n} {V : Fields (r+1) → Fields (r+1)} {w : Fields (r+1)}
    (hV : AnalyticAt ℝ V w) (hu : AnalyticAt ℝ u (p+C (V w)))
    (hh : AnalyticAt ℝ h (p+C (V w))) (hg : AnalyticAt ℝ g (p+C (V w)))
    (hr : Regular C (pack u h) (p+C (V w)))
    (hi : ∀ᶠ q in 𝓝 w, pack u h (p+C (V q))=q) :
    Regular C (pack g h) (p+C (V w)) ↔
      deriv (fun t => g (p+C (V (line w (direction r) t)))) 0 ≠ 0 := by
  let d := direction r
  let z := line w d
  let v := fderiv ℝ V w d
  let W (t : ℝ) := p+C (V (z t))
  have hz : HasDerivAt z d 0 := line_deriv w d
  have h0 : w=z 0 := by simp [z,line]
  have hW : HasDerivAt W (C v) 0 :=
    (C.hasFDerivAt.comp_hasDerivAt 0
      (hV.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hz h0)).const_add p
  have he : p+C (V w) = W 0 := by unfold W; rw [←h0]
  have hY := (analytic_pack hu hh).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW he
  have ht : Tendsto z (𝓝 0) (𝓝 w) := h0.symm ▸ hz.continuousAt.tendsto
  have hv : fderiv ℝ (pack u h) (p+C (V w)) (C v)=d :=
    hY.unique (hz.congr_of_eventuallyEq (ht.eventually hi))
  have hd := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW he
  exact (exchange_regular hu hh hg hr hv).trans (by rw [←hd.deriv]; rfl)

#print axioms inverse_axis
#print axioms ae_regular_test
#print axioms pack_deriv
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers

/-! ## Analytic inverse curves with the readings fixed

When the date row fails to restore full rank throughout a neighborhood,
the date is locally constant on every inverse curve in that neighborhood.
Any successful spectral replacement has nonzero slope on the same curve. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
variable {p : Fields n} {B : Fields (r+1) →L[ℝ] Fields n}
    {u f : Fields n → ℝ} {h : Fields n → Fields r}
    {V : Fields (r+1) → Fields (r+1)} {w : Fields (r+1)}

private theorem inverse_map {Y : Fields n → Fields (r+1)}
    (ha : AnalyticAt ℝ Y p) (hr : Regular B Y p) :
    ∃ V : Fields (r+1) → Fields (r+1), AnalyticAt ℝ V (Y p) ∧ V (Y p)=0 ∧
      ∀ᶠ w in 𝓝 (Y p), Y (p+B (V w))=w := by
  let g (x : Fields (r+1)) := p+B x
  have h0 : g 0=p := by simp [g]
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (B.analyticAt 0)
  have hD : HasFDerivAt g B 0 := B.hasFDerivAt.const_add p
  have han := ha.comp_of_eq hg h0
  let e := (LinearEquiv.ofInjectiveEndo ((fderiv ℝ Y p).comp B).toLinearMap hr).toContinuousLinearEquiv
  have hA : fderiv ℝ (Y ∘ g) 0=e.toContinuousLinearMap := by
    have hy : HasFDerivAt Y (fderiv ℝ Y p) (g 0) := by
      rw [h0]; exact ha.differentiableAt.hasFDerivAt
    have h1 := hy.comp 0 hD
    exact h1.fderiv
  have hd : HasStrictFDerivAt (Y ∘ g) e.toContinuousLinearMap 0 := by
    rw [←hA]; exact han.hasStrictFDerivAt
  have hi := (hd.toOpenPartialHomeomorph (Y ∘ g)).analyticAt_symm'
    hd.mem_toOpenPartialHomeomorph_source han hA
  let W := hd.localInverse (Y ∘ g) e 0
  have hW : AnalyticAt ℝ W ((Y ∘ g) 0) := hi
  have he : (Y ∘ g) 0=Y p := congrArg Y h0
  refine ⟨W,?_,?_,?_⟩
  · rwa [←he]
  · rw [←he]; exact hd.localInverse_apply_image
  · rw [←he]; exact hd.eventually_right_inverse

private theorem constant_of_zero {g : ℝ → ℝ}
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g t ∧ deriv g t=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), g t=g 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  have hh := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (f:=g) (C:=0) (fun _ hx => (h hx).1)
    (fun _ hx => by rw [(h hx).2,norm_zero]) (Metric.mem_ball_self hδ) ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh

private theorem line_constant {g : Fields (r+1) → ℝ}
    (hg : AnalyticAt ℝ g w) (d : Fields (r+1))
    (hh : ∀ᶠ y in 𝓝 w, deriv (fun t => g (line y d t)) 0=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (line w d t)=g w := by
  have h0 : line w d 0=w := by simp [line]
  have ht : Tendsto (line w d) (𝓝 0) (𝓝 w) := by
    have h := (line_deriv w d).continuousAt.tendsto
    rw [h0] at h
    exact h
  have h : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (g ∘ line w d) t ∧
      deriv (g ∘ line w d) t=0 := by
    filter_upwards [ht.eventually (hg.eventually_analyticAt.and hh)] with t ht
    have hd : HasDerivAt (line w d) d t := by
      have h := ((hasDerivAt_id' t).smul_const d).const_add w
      rw [one_smul] at h
      exact h
    have he := ht.1.differentiableAt.hasFDerivAt
    have h1 := he.comp_hasDerivAt t hd
    have h2 := he.comp_hasDerivAt_of_eq 0 (line_deriv (line w d t) d)
      (show line w d t=line (line w d t) d 0 by simp [line])
    exact ⟨h1.differentiableAt,h1.deriv.trans (h2.deriv.symm.trans ht.2)⟩
  simpa only [Function.comp_apply,h0] using constant_of_zero h

private theorem fixed_date
    (hhi : ∀ᶠ y in 𝓝 w, pack u h (p+B (V y))=y)
    (hh : ∀ᶠ y in 𝓝 w, AnalyticAt ℝ V y ∧ AnalyticAt ℝ u (p+B (V y)) ∧
      AnalyticAt ℝ h (p+B (V y)) ∧ AnalyticAt ℝ f (p+B (V y)) ∧
      Regular B (pack u h) (p+B (V y)) ∧ ¬Regular B (pack f h) (p+B (V y))) :
    ∀ᶠ t in 𝓝 (0:ℝ), f (p+B (V (line w (direction r) t)))=f (p+B (V w)) := by
  have h := hh.self_of_nhds
  apply line_constant (g:=fun y => f (p+B (V y)))
  · exact h.2.2.2.1.comp (f:=fun y => p+B (V y))
      (analyticAt_const.add ((B.analyticAt _).comp h.1))
  filter_upwards [hh,eventually_eventually_nhds.mpr hhi] with y hy he
  obtain ⟨ha,hu,hh,hf,hr,hn⟩ := hy
  exact not_ne_iff.mp (mt (inverse_axis ha hu hh hf hr he).mpr hn)

variable {J : Type} [Fintype J] {a b : J → Fields n → ℝ}

/-- A contact equation in a chart, with a finite list of distinct
actions. Only the first derivatives of their differences are tested. -/
def Contact (a b : J → Fields n → ℝ) (f : Fields n → ℝ) (x : Fields n) :=
  ∑ i, (a i x:ℂ)*Complex.exp ((-Complex.I*(f x:ℂ))*(b i x:ℂ)) = 0

private theorem impossible
    (hhi : ∀ᶠ y in 𝓝 w, pack u h (p+B (V y))=y)
    (hh : ∀ᶠ y in 𝓝 w, AnalyticAt ℝ V y ∧ AnalyticAt ℝ u (p+B (V y)) ∧
      AnalyticAt ℝ h (p+B (V y)) ∧ AnalyticAt ℝ f (p+B (V y)) ∧
      Regular B (pack u h) (p+B (V y)) ∧ ¬Regular B (pack f h) (p+B (V y)))
    (hz : ∀ᶠ y in 𝓝 w, Contact a b f (p+B (V y)))
    (ha : ∀ i, Along (fun y => a i (p+B (V y))) w (direction r))
    (hb : ∀ i, Along (fun y => b i (p+B (V y))) w (direction r))
    (hd : ∀ i j, i ≠ j → AnalyticAt ℝ (fun x => b i x-b j x) (p+B (V w)) ∧
      Regular B (pack (fun x => b i x-b j x) h) (p+B (V w)))
    (hf : f (p+B (V w)) ≠ 0) : ∀ i, a i (p+B (V w))=0 := by
  let A (i : J) (y) := a i (p+B (V y))
  let D (i : J) (y) := b i (p+B (V y))
  refine curve_sum (a:=A) (b:=D) ha hb ?_
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hf)) ?_
  · obtain ⟨hV,hu,hh,_,hr,_⟩ := hh.self_of_nhds
    intro i j hij
    exact (inverse_axis hV hu hh (hd i j hij).1 hr hhi).mp (hd i j hij).2
  have ht : Tendsto (line w (direction r)) (𝓝 0) (𝓝 w) := by
    simpa only [line,zero_smul,add_zero] using (line_deriv w (direction r)).continuousAt.tendsto
  filter_upwards [fixed_date hhi hh,ht.eventually hz] with t he h
  unfold Contact at h
  rw [he] at h
  exact h

/-- Algebraicity on the original affine plane. The coefficients
of the plane and its offset may be included in the base field. -/
def AlgebraicOn (F : Type) [Field F] [Algebra F ℂ] (p : Fields n)
    (B : Fields (r+1) →L[ℝ] Fields n) (g : Fields n → ℝ) :=
  ∀ v, IsAlgebraic (sampledField F v) (g (p+B v):ℂ)

private theorem pick {L M : Fields (r+1) → Prop} (hn : ∀ᶠ y in 𝓝 w, L y)
    (hm : ∀ᵐ y : Fields (r+1) ∂volume, M y) :
    ∃ y, (∀ᶠ z in 𝓝 y, L z) ∧ M y := by
  obtain ⟨U,hU,ho,hw⟩ := mem_nhds_iff.mp hn
  obtain ⟨y,hy,hm'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_ne_zero volume ⟨w,hw⟩) (ae_restrict_of_ae hm)
  exact ⟨y,Filter.eventually_of_mem (ho.mem_nhds hy) (fun _ h => hU h),hm'⟩

/-- An analytic contact cannot be a function of the retained readings
on a neighborhood if every action difference still changes on a fiber. -/
theorem nonsingular_near (F : Type) [Field F] [Algebra F ℂ] [Countable F]
    (hu : AnalyticAt ℝ u p) (hh : AnalyticAt ℝ h p) (hf : AnalyticAt ℝ f p)
    (hf₀ : f p ≠ 0) (hr : Regular B (pack u h) p)
    (hc : ∀ᶠ x in 𝓝 p, Contact a b f x)
    (ha : ∀ i, AnalyticAt ℝ (a i) p) (hb : ∀ i, AnalyticAt ℝ (b i) p)
    (hn : ∃ i, a i p ≠ 0)
    (hs : ∀ i j, i ≠ j → Regular B (pack (fun x => b i x-b j x) h) p)
    (hk : ∀ i, AlgebraicOn F p B (fun x => pack u h x i))
    (hka : ∀ i, AlgebraicOn F p B (a i)) (hkb : ∀ i, AlgebraicOn F p B (b i)) :
    ∃ᶠ x in 𝓝 p, Regular B (pack f h) x := by
  intro bad
  obtain ⟨i₀,hi₀⟩ := hn
  let Y := pack u h
  obtain ⟨V,hV,h0,hVY⟩ := inverse_map (analytic_pack hu hh) hr
  let W (q) := p+B (V q)
  have hw : AnalyticAt ℝ W (Y p) := analyticAt_const.add ((B.analyticAt _).comp hV)
  have hwp : W (Y p)=p := by simp only [W,Y,h0,map_zero,add_zero]
  have hlim := hw.continuousAt.tendsto
  rw [hwp] at hlim
  have hsep : ∀ᶠ x in 𝓝 p, ∀ i j, i ≠ j →
      Regular B (pack (fun x => b i x-b j x) h) x := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : i=j
    · exact .of_forall fun _ h => (h he).elim
    exact (regular_near B _ (analytic_pack ((hb i).sub (hb j)) hh) (hs i j he)).mono
      fun _ h _ => h
  have hgood : ∀ᶠ q in 𝓝 (Y p),
      AnalyticAt ℝ V q ∧ AnalyticAt ℝ u (W q) ∧ AnalyticAt ℝ h (W q) ∧
      AnalyticAt ℝ f (W q) ∧ Regular B (pack u h) (W q) ∧ ¬Regular B (pack f h) (W q) :=
    hV.eventually_analyticAt.and (hlim.eventually (hu.eventually_analyticAt.and
      (hh.eventually_analyticAt.and (hf.eventually_analyticAt.and
      ((regular_near B _ (analytic_pack hu hh) hr).and bad)))))
  have hval := (hlim.eventually (hf.continuousAt.eventually_ne hf₀)).and
    (hlim.eventually ((ha i₀).continuousAt.eventually_ne hi₀))
  have hnear := hgood.and (hVY.and ((hlim.eventually hc).and ((hlim.eventually hsep).and hval)))
  have hal : ∀ᶠ q in 𝓝 (Y p), ∀ i, AnalyticAt ℝ (a i ∘ W) q ∧
      AnalyticAt ℝ (b i ∘ W) q ∧ AnalyticAt ℝ (b i) (W q) :=
    Filter.eventually_all.mpr fun i => ((ha i).comp_of_eq hw hwp).eventually_analyticAt.and
      (((hb i).comp_of_eq hw hwp).eventually_analyticAt.and (hlim.eventually (hb i).eventually_analyticAt))
  obtain ⟨w,hwi,hwa,hwb⟩ := pick (hnear.and hal)
    ((ae_all_iff.mpr fun i => ae_restricted F (a i ∘ W)).and
      (ae_all_iff.mpr fun i => ae_restricted F (b i ∘ W)))
  obtain ⟨⟨hwg,hwe,_,hwsep,hwf,hi⟩,hwal⟩ := hwi.self_of_nhds
  have hkw (i) : IsAlgebraic (sampledField F (V w)) (w i:ℂ) := by
    have hh := hk i (V w)
    dsimp only at hh
    rw [hwe] at hh
    exact hh
  apply hi
  refine impossible (p:=p) (B:=B) (u:=u) (h:=h) (f:=f) (V:=V) (a:=a) (b:=b)
    (hwi.mono fun _ h => h.1.2.1) (hwi.mono fun _ h => h.1.1)
    (hwi.mono fun _ h => h.1.2.2.1)
    (fun i => hwa i (V w) hkw (hwal i).1 (hka i _) _)
    (fun i => hwb i (V w) hkw (hwal i).2.1 (hkb i _) _) ?_ hwf i₀
  intro i j hij
  exact ⟨(hwal i).2.2.sub (hwal j).2.2,hwsep i j hij⟩

#print axioms nonsingular_near
#print axioms fixed_date
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
