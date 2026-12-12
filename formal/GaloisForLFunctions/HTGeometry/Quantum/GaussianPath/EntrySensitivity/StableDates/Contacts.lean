import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Germs
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.StableContacts.FirstPassage

/-! # Persistence and isolation of a circuit-distance level

On the full matrix family, finitely many equations detect the
boundary. Applying the same result to the graph itself forces
a contact to persist even if the distance only touches the level. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
noncomputable section
open Matrix Set MeasureTheory Filter Topology Metric
open scoped Matrix.Norms.L2Operator
open PhaseBoundary PhaseBoundary.FiniteCertificates

variable {n N : ℕ}
abbrev Evolution (n N : ℕ) := Fields n × ℝ → Square (Bits N)
abbrev Test (N : ℕ) := EntryPolynomial N ℚ

def probe (U : Evolution n N) (p : Test N) (z : Fields n × ℝ) :=
  entryEval (Rat.castHom ℝ) (U z) p

private theorem analytic_probe (U : Evolution n N) (p : Test N)
    {x : Fields n × ℝ} (hx : AnalyticAt ℝ U x) :
    AnalyticAt ℝ (probe U p) x := by
  let ev := entryEval (N:=N) (Rat.castHom ℝ)
  have hc (i : Bits N × Bits N × Bool) :
      AnalyticAt ℝ (fun z => ev (U z) (MvPolynomial.X i)) x := by
    obtain ⟨i,j,b⟩ := i
    let e : Square (Bits N) →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L := e.mkContinuous 1 fun M => (norm_entry_le_l2_opNorm M i j).trans_eq (one_mul ‖M‖).symm
    have hij : AnalyticAt ℝ (fun z => U z i j) x := (L.analyticAt _).comp (f:=U) hx
    cases b
    · simpa only [ev,entryEval,MvPolynomial.eval₂Hom_X',Bool.false_eq_true,if_false,
        Function.comp_def,Complex.reCLM_apply] using
        (Complex.reCLM.analyticAt _).comp (f:=fun z => U z i j) hij
    · simpa only [ev,entryEval,MvPolynomial.eval₂Hom_X',if_true,Function.comp_def,
        Complex.imCLM_apply] using (Complex.imCLM.analyticAt _).comp (f:=fun z => U z i j) hij
  change AnalyticAt ℝ (fun z => ev (U z) p) x
  induction p using MvPolynomial.induction_on with
  | C q => simpa only [ev,entryEval,MvPolynomial.eval₂Hom_C] using
      (show AnalyticAt ℝ (fun _ : Fields n × ℝ => (Rat.castHom ℝ) q) x from analyticAt_const)
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,Pi.mul_def] using hp.mul (hc i)

def error (U : Evolution n N) (s : ℕ) (z : Fields n × ℝ) :=
  infDist (U z) (phaseCircuitMatrixImageAtMost N s)

def Touch (d : Fields n × ℝ → ℝ) (r : ℝ) (z : Fields n × ℝ) :=
  d z = r ∧ z ∈ closure {w | 0 < d w ∧ d w ≠ r}

private theorem persists {U : Evolution n N} (hU : ∀ z, AnalyticAt ℝ U z)
    (s : ℕ) {r : ℚ} (hr : 0 < (r:ℝ)) {x : Fields n} {g : Fields n → ℝ}
    (hg : AnalyticAt ℝ g x) (hd : error U s (x,g x) = (r:ℝ))
    (h : ∀ p, probe U p (x,g x)=0 → ∀ᶠ y in 𝓝 x, probe U p (y,g y)=0) :
    ∀ᶠ y in 𝓝 x, error U s (y,g y)=(r:ℝ) := by
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let B := ball x a
  let V (y : B) := U (y.val,g y.val)
  let D (y : Fields n) := error U s (y,g y)
  let u : B := ⟨x,mem_ball_self ha⟩
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  have hV : Continuous V := hu.comp (continuous_subtype_val.prodMk
    (continuous_iff_continuousAt.mpr fun y : B =>
      (hball y.property).continuousAt.comp continuous_subtype_val.continuousAt))
  have hp : ∀ᶠ y in 𝓝 x, 0 < D y :=
    (((continuous_infDist_pt _).comp hu).continuousAt.comp
      (continuousAt_id.prodMk hg.continuousAt)).eventually (lt_mem_nhds (hr.trans_eq hd.symm))
  by_contra he
  have hcl : u ∈ closure {v : B | 0 < D v.val ∧ D v.val ≠ (r:ℝ)} := by
    apply Metric.mem_closure_iff.mpr
    intro b hb
    have hf : ∃ᶠ y in 𝓝 x, D y≠(r:ℝ) := fun h' => he (h'.mono fun _ hy => not_not.mp hy)
    have hₐ : ∀ᶠ y in 𝓝 x, y ∈ ball x a := ball_mem_nhds _ ha
    have hᵦ : ∀ᶠ y in 𝓝 x, y ∈ ball x b := ball_mem_nhds _ hb
    obtain ⟨y,hy,h₁,h₂,h₃⟩ := (hf.and_eventually (hp.and (hₐ.and hᵦ))).exists
    exact ⟨⟨y,h₂⟩,⟨h₁,hy⟩,show dist x y < b from (dist_comm x y).trans_lt h₃⟩
  obtain ⟨F,hF,hw⟩ := matrix_level_equations (Rat.castHom ℝ) V hV s r
  obtain ⟨p,hp',hz⟩ := hw u hd hcl
  obtain ⟨v,hv⟩ := hF p hp'
  have ht : AnalyticOnNhd ℝ (fun y => probe U p (y,g y)) B := fun y hy =>
    (analytic_probe U p (hU _)).comp (f:=fun z => (z,g z)) (analyticAt_id.prod (hball hy))
  exact hv (ht.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball x a).isPreconnected u.property (h p hz) v.property)

/-- Every contact with a positive rational level has a persistent
analytic date, locally unique among all boundary contacts. -/
theorem ae_contacts {U : Evolution n N} (hU : ∀ z, AnalyticAt ℝ U z) :
    ∀ᵐ x ∂volume, ∀ (s : ℕ) (r : ℚ), 0 < (r:ℝ) → ∀ t : ℝ, Touch (error U s) r (x,t) →
      ∃ g : Fields n → ℝ, AnalyticAt ℝ g x ∧ g x=t ∧
        (∀ᶠ y in 𝓝 x, error U s (y,g y)=(r:ℝ)) ∧
        ∀ᶠ z in 𝓝 (x,t), Touch (error U s) r z → g z.1=z.2 := by
  letI : Countable (Test N) := AddMonoidAlgebra.coeff_injective.countable
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  filter_upwards [ae_charts (probe U) (fun p z => analytic_probe U p (hU z))]
    with x hx s r hr t ht
  obtain ⟨F,hF,hw⟩ := matrix_level_equations (Rat.castHom ℝ) U hu s r
  obtain ⟨p,hp,hz⟩ := hw _ ht.1 ht.2
  obtain ⟨g,hg,he,h₁,h₂⟩ := hx t ⟨p,hF p hp,hz⟩
  subst t
  refine ⟨g,hg,rfl,persists hU s hr hg ht.1 h₁,?_⟩
  have hall : ∀ᶠ z in 𝓝 (x,g x), ∀ p ∈ F, probe U p z=0 → g z.1=z.2 :=
    (eventually_all_finset F).mpr fun i hi => h₂ i (hF i hi)
  filter_upwards [hall] with z h ht'
  obtain ⟨q,hq,hz'⟩ := hw z ht'.1 ht'.2
  exact h q hq hz'
end

/-! ## The first absolute contact is locally independent of the origin

Regard the origin as another parameter and minimize over elapsed
time in a closed set. Continuity places the minimizer in the unique
local time graph. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
variable {n : ℕ}
open private firstClosed firstClosed_least continuous_first_of_graph from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.StableContacts.FirstPassage
open private contact_closure from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts

def First (d : Fields n × ℝ → ℝ) (r : ℝ) (x : Fields n) (a v : ℝ) :=
  a < v ∧ d (x,v)=r ∧ ∀ t∈Ico a v, d (x,t)≠r

theorem First.touch {d : Fields n × ℝ → ℝ} {r : ℝ} {x : Fields n} {a v : ℝ}
    (h : First d r x a v) (hc : Continuous d) (hr : 0 < r) : Touch d r (x,v) := by
  let f (t : ℝ) := (x,t)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have hcl := contact_closure (hc.comp hf) h.1 hr h.2.1 (fun _ ht => h.2.2 _ ⟨ht.1.le,ht.2⟩)
  exact ⟨h.2.1,hf.closure_preimage_subset {w | 0 < d w ∧ d w ≠ r} hcl⟩

private theorem shift_first {d : Fields n × ℝ → ℝ} {r : ℝ}
    (hc : Continuous d) (hr : 0 < r) {x : Fields n} {a : ℝ}
    {g : Fields n → ℝ} (hg : ContinuousAt g x) (h : First d r x a (g x))
    (hz : ∀ᶠ y in 𝓝 x, d (y,g y)=r)
    (honly : ∀ᶠ z in 𝓝 (x,g x), Touch d r z → g z.1=z.2) :
    ∀ᶠ p in 𝓝 (x,a), First d r p.1 p.2 (g p.1) := by
  let Z := {w : (Fields n × ℝ) × ℝ | d (w.1.1,w.1.2+w.2)=r}
  let G (p : Fields n × ℝ) := g p.1-p.2
  let T := firstClosed Z
  have hZ : IsClosed Z := isClosed_eq (hc.comp
    ((continuous_fst.fst).prodMk (continuous_fst.snd.add continuous_snd))) continuous_const
  have he (p : Fields n × ℝ) : p.2+G p = g p.1 := by unfold G; ring
  have hp : 0 < G (x,a) := sub_pos.mpr h.1
  have hG : ContinuousAt G (x,a) :=
    (hg.comp continuousAt_fst).sub continuousAt_snd
  have hm : IsLeast {t : ℝ | 0≤t ∧ ((x,a),t)∈Z} (G (x,a)) := by
    refine ⟨⟨hp.le,?_⟩,?_⟩
    · change d (x,a+G (x,a)) = r
      rw [show a+G (x,a)=g x from he _,h.2.1]
    intro t ht
    apply le_of_not_gt
    intro hl
    exact h.2.2 (a+t) ⟨le_add_of_nonneg_right ht.1,by
      change t < g x-a at hl
      linarith only [hl]⟩ ht.2
  have hh : ∀ᶠ p in 𝓝 (x,a), (p,G p) ∈ Z := by
    filter_upwards [continuousAt_fst.tendsto hz] with p h'
    change d (p.1,p.2+G p)=r
    rwa [he]
  have ht : ContinuousAt T (x,a) := continuous_first_of_graph hZ G _ hG hp hm hh
  have hta : T (x,a)=G (x,a) := (firstClosed_least hZ _ hp.le hm.1.2).unique hm
  have ht' : Tendsto (fun p => (p.1,p.2+T p)) (𝓝 (x,a)) (𝓝 (x,g x)) := by
    have hh' : ContinuousAt (fun p => (p.1,p.2+T p)) (x,a) :=
      continuousAt_fst.prodMk (continuousAt_snd.add ht)
    have eq : a+T (x,a)=g x := by rw [hta]; exact he (x,a)
    simpa only [ContinuousAt,eq] using hh'
  have hpos : ∀ᶠ p in 𝓝 (x,a), 0 < T p :=
    ht.eventually (lt_mem_nhds (hp.trans_eq hta.symm))
  filter_upwards [hh,hG.eventually (lt_mem_nhds hp),hpos,ht'.eventually honly] with p hz' hp' ht₀ hq
  have hl : IsLeast {u : ℝ | 0≤u ∧ (p,u) ∈ Z} (T p) := firstClosed_least hZ p hp'.le hz'
  have first : First d r p.1 p.2 (p.2+T p) := by
    refine ⟨lt_add_of_pos_right _ ht₀,hl.1.2,?_⟩
    intro u hu hu'
    have hh' : (p,u-p.2)∈Z := by
      change d (p.1,p.2+(u-p.2))=r
      rwa [show p.2+(u-p.2)=u by ring]
    have hu₀ := hl.2 ⟨sub_nonneg.mpr hu.1,hh'⟩
    linarith only [hu₀,hu.2]
  have eq : g p.1 = p.2+T p := hq (first.touch hc hr)
  rwa [eq]

theorem ae_first {N : ℕ} {U : Evolution n N} (hU : ∀ z, AnalyticAt ℝ U z) :
    ∀ᵐ x ∂volume, ∀ (s : ℕ) (r : ℚ), 0 < (r:ℝ) → ∀ a v,
      First (error U s) r x a v → ∃ g : Fields n → ℝ, AnalyticAt ℝ g x ∧ g x=v ∧
      ∀ᶠ p in 𝓝 (x,a), First (error U s) r p.1 p.2 (g p.1) := by
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun z => (hU z).continuousAt
  filter_upwards [ae_contacts hU] with x hx s r hr a v h
  have hc : Continuous (error U s) := (continuous_infDist_pt _).comp hu
  obtain ⟨g,hg,he,hz,ho⟩ := hx s r hr v (h.touch hc hr)
  subst v
  exact ⟨g,hg,rfl,shift_first hc hr hg.continuousAt h hz ho⟩
end

#print axioms ae_contacts
#print axioms ae_first
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
