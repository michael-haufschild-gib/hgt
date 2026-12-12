import GaloisForLFunctions.HTGeometry.LocalAnalyticNullPreimage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.MultipleRoots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.StableContacts.FirstPassage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Analytic identities on typical parameter germs

For a countable collection of locally analytic functions, almost
every parameter detects the zero germ by evaluation alone. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
noncomputable section
open Set MeasureTheory Filter Topology Metric
abbrev Fields (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

theorem ae_germ (f : Fields n → ℝ) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ f x → f x=0 → ∀ᶠ y in 𝓝 x, f y=0 := by
  classical
  let Z := {x | AnalyticAt ℝ f x ∧ f x=0 ∧ ¬∀ᶠ y in 𝓝 x, f y=0}
  have local_null (x : Z) : ∃ r > (0:ℝ), volume (ball x.val r ∩ Z)=0 := by
    obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp x.property.1.eventually_analyticAt
    have hne : ∃ y ∈ ball x.val r, f x.val ≠ f y := by
      by_contra! h
      apply x.property.2.2
      filter_upwards [ball_mem_nhds x.val hr] with y hy
      exact (h y hy).symm.trans x.property.2.1
    have hA : AnalyticOnNhd ℝ f (ball x.val r) := fun _ hy => ha hy
    have h := analytic_preimage_volume_eq_zero_ball hr (Subset.rfl) hA
      ⟨x.val,mem_ball_self hr,hne⟩ ({0}:Set ℝ) (measure_singleton _)
    refine ⟨r,hr,measure_mono_null ?_ h⟩
    intro y hy
    exact ⟨hy.1,hy.2.2.1⟩
  choose r hr hz using local_null
  let U (x : Z) := ball x.val (r x)
  have hcov : Z ⊆ ⋃ x : Z, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨I,hI,hcover⟩ := (IsLindelof.of_coe (s:=Z)).elim_countable_subcover U
    (fun _ => isOpen_ball) hcov
  have hn : volume Z=0 := by
    apply measure_mono_null _ ((measure_biUnion_null_iff hI).mpr fun i _ => hz i)
    intro x hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hi,hu⟩ := mem_iUnion.mp hi'
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hu,hx⟩⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx ha h
  by_contra he
  exact hx ⟨ha,h,he⟩

/-- A single parameter slice witnesses nontriviality for almost
every field. No countability assumption on the dates is needed. -/
theorem ae_slice {f : Fields n × ℝ → ℝ} (ha : ∀ p, AnalyticAt ℝ f p) :
    ∀ᵐ x ∂volume, (∃ p, f p ≠ 0) → ∀ t : ℝ, ∃ᶠ v in 𝓝 t, f (x,v) ≠ 0 := by
  by_cases h : ∃ p, f p ≠ 0
  · obtain ⟨⟨y,s⟩,hs⟩ := h
    let F (x : Fields n) := f (x,s)
    have hF : AnalyticOnNhd ℝ F univ :=
      fun x _ => (ha (x,s)).comp (f:=fun z : Fields n => (z,s)) (analyticAt_id.prod analyticAt_const)
    filter_upwards [ae_germ F] with x hx _ t he
    have hne : ∀ᶠ v in 𝓝 t, ¬f (x,v) ≠ 0 := he
    have hzero : (fun v => f (x,v)) =ᶠ[𝓝 t] fun _ => 0 := hne.mono fun _ hv => not_not.mp hv
    have ht : AnalyticOnNhd ℝ (fun v => f (x,v)) univ := fun v _ =>
      (ha (x,v)).comp (f:=fun z : ℝ => (x,z)) (analyticAt_const.prod analyticAt_id)
    have hxs : F x=0 := ht.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ t) hzero (mem_univ s)
    exact hs (hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ x) (hx (hF _ (mem_univ x)) hxs) (mem_univ y))
  exact ae_of_all _ fun _ h' => (h h').elim
end

/-! ## All finite time contacts of one analytic equation

Use the simple root of the penultimate derivative. Countably many
such charts suffice even at multiple zeros. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
variable {n : ℕ}
open private partialTime analytic_time next_time from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.MultipleRoots
open private date_chart from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.Branches

private theorem simple_charts (f : Fields n × ℝ → ℝ) :
    ∃ G : Set (Fields n → ℝ), G.Countable ∧ ∀ p : Fields n × ℝ, AnalyticAt ℝ f p →
      f p=0 → fderiv ℝ f p (0,1) ≠ 0 → ∃ g ∈ G, AnalyticAt ℝ g p.1 ∧ g p.1=p.2 := by
  classical
  let Z := {p : Fields n × ℝ | AnalyticAt ℝ f p ∧ f p=0 ∧ fderiv ℝ f p (0,1) ≠ 0}
  choose g hg using fun p : Z => date_chart p.property.1 p.property.2.1 p.property.2.2
  let U (p : Z) := {q : Fields n × ℝ | AnalyticAt ℝ (g p) q.1 ∧ (f q=0 → g p q.1=q.2)}
  obtain ⟨I,hI,hcover⟩ := (IsLindelof.of_coe (s:=Z)).elim_nhds_subcover'
    (fun p hp => U ⟨p,hp⟩) (fun p hp => hg ⟨p,hp⟩)
  letI : Countable I := hI.to_subtype
  refine ⟨range (fun i : I => g i.val),countable_range _,?_⟩
  intro p hf hz hd
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (show p ∈ Z from ⟨hf,hz,hd⟩))
  obtain ⟨hi,hu⟩ := mem_iUnion.mp hj
  exact ⟨g j,⟨⟨j,hi⟩,rfl⟩,hu.1,hu.2 hz⟩

theorem time_order {f : Fields n × ℝ → ℝ} {x : Fields n} {t : ℝ}
    (hf : AnalyticAt ℝ f (x,t)) (hz : f (x,t)=0) (hn : ∃ᶠ u in 𝓝 t, f (x,u) ≠ 0) :
    ∃ m : ℕ, (∀ j ≤ m, partialTime j f (x,t)=0) ∧ partialTime (m+1) f (x,t) ≠ 0 := by
  let F (u : ℝ) := f (x,u)
  have ha : AnalyticAt ℝ F t := hf.comp (analyticAt_const.prod analyticAt_id)
  have hord : analyticOrderAt F t≠⊤ := fun h =>
    hn ((analyticOrderAt_eq_top.mp h).mono fun _ hu => not_not.mpr hu)
  obtain ⟨m,he⟩ := ENat.ne_top_iff_exists.mp hord
  have hj := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp he.symm
  cases m with
  | zero => exact False.elim (hj.2 (by simpa only [iteratedDeriv_zero,F] using hz))
  | succ m => exact ⟨m,fun j hj' => hj.1 j (Nat.lt_succ_of_le hj'),hj.2⟩

theorem charts (f : Fields n × ℝ → ℝ) :
    ∃ G : Set (Fields n → ℝ), G.Countable ∧ ∀ x t, AnalyticAt ℝ f (x,t) → f (x,t)=0 →
      (∃ᶠ u in 𝓝 t, f (x,u) ≠ 0) → ∃ g ∈ G, AnalyticAt ℝ g x ∧ g x=t := by
  choose G hG hh using fun j : ℕ => simple_charts (partialTime j f)
  refine ⟨⋃ j, G j,countable_iUnion hG,?_⟩
  intro x t hf hz hn
  obtain ⟨m,hj,hm⟩ := time_order hf hz hn
  have hd := analytic_time m hf
  obtain ⟨g,hg,ha,he⟩ := hh m (x,t) hd (hj m le_rfl)
    (by rw [next_time hd.differentiableAt]; exact hm)
  exact ⟨g,mem_iUnion.mpr ⟨m,hg⟩,ha,he⟩
end

/-! ## Isolation of a persistent analytic time root

If all lower derivatives vanish on a graph and the next one is
nonzero, Rolle's theorem rules out a second nearby root at every
nearby parameter. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
variable {n : ℕ}
open private partialTime analytic_time next_time from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.MultipleRoots

private theorem step (f : Fields n × ℝ → ℝ) (g : Fields n → ℝ)
    (hc : Continuous f) {x : Fields n} {t : ℝ} (hg : ContinuousAt g x)
    (he : g x=t) (hz : ∀ᶠ y in 𝓝 x, f (y,g y)=0)
    (hd : ∀ᶠ p in 𝓝 (x,t), deriv (fun u => f (p.1,u)) p.2=0 → g p.1=p.2) :
    ∀ᶠ p in 𝓝 (x,t), f p=0 → g p.1=p.2 := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hd
  have hgr := hg (by rw [he]; exact ball_mem_nhds t hr : ball t r ∈ 𝓝 (g x))
  filter_upwards [ball_mem_nhds (x,t) hr,
    continuousAt_fst.tendsto hgr,continuousAt_fst.tendsto hz] with p hp hp' hg' h
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  have h₁ : |p.2-t| < r := by simpa only [Real.dist_eq] using hp.2
  have h₂ : |g p.1-t| < r := by
    change g p.1 ∈ ball t r at hp'
    rwa [mem_ball,Real.dist_eq] at hp'
  let F (u : ℝ) := f (p.1,u)
  have hF : Continuous F := hc.comp (continuous_const.prodMk continuous_id)
  have eq (u : ℝ) (hu : |u-t| < r) (hd' : deriv F u=0) : g p.1=u := by
    have hm : (p.1,u) ∈ ball (x,t) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hp.1,by simpa only [Real.dist_eq] using hu⟩
    exact hh hm hd'
  have heq : F (g p.1)=F p.2 := hg'.trans h.symm
  rw [abs_lt] at h₁ h₂
  rcases lt_trichotomy (g p.1) p.2 with hlt|he'|hlt
  · obtain ⟨u,hu,hd'⟩ := exists_deriv_eq_zero hlt hF.continuousOn heq
    exact (hu.1.ne (eq u (abs_lt.mpr
      ⟨by linarith only [hu.1,h₂.1],by linarith only [hu.2,h₁.2]⟩) hd')).elim
  · exact he'
  obtain ⟨u,hu,hd'⟩ := exists_deriv_eq_zero hlt hF.continuousOn heq.symm
  exact (hu.2.ne' (eq u (abs_lt.mpr
    ⟨by linarith only [hu.1,h₁.1],by linarith only [hu.2,h₂.2]⟩) hd')).elim

/-- All time derivatives of a given analytic equation are tested
on the graph. Hence a multiple root cannot split nearby. -/
theorem ae_isolation (f : Fields n × ℝ → ℝ) (ha : ∀ p, AnalyticAt ℝ f p)
    (g : Fields n → ℝ) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ g x → (∃ p, f p ≠ 0) →
      ∀ᶠ p in 𝓝 (x,g x), f p=0 → g p.1=p.2 := by
  let B (j : ℕ) (y : Fields n) := partialTime j f (y,g y)
  have hA (j : ℕ) (p) := analytic_time j (ha p)
  have hC (j : ℕ) : Continuous (partialTime j f) :=
    continuous_iff_continuousAt.mpr fun p => (hA j p).continuousAt
  filter_upwards [ae_all_iff.mpr (fun j => ae_germ (B j)),ae_slice ha] with x hx hs hg hn
  by_cases hz : f (x,g x)=0
  · obtain ⟨m,hj,hm⟩ := time_order (ha _) hz (hs hn (g x))
    have aux (j : ℕ) (h : j ≤ m+1) :
        ∀ᶠ p in 𝓝 (x,g x), partialTime j f p=0 → g p.1=p.2 := by
      refine Nat.decreasingInduction (motive:=fun j _ =>
        ∀ᶠ p in 𝓝 (x,g x), partialTime j f p=0 → g p.1=p.2) ?_ ?_ h
      · intro j h ih
        have ha' : AnalyticAt ℝ (B j) x :=
          (hA j _).comp (f:=fun z => (z,g z)) (analyticAt_id.prod hg)
        apply step _ _ (hC j) hg.continuousAt rfl (hx j ha' (hj j (by omega)))
        simpa only [partialTime,iteratedDeriv_succ] using ih
      filter_upwards [(hC (m+1)).continuousAt.eventually_ne hm] with p hp h'
      exact (hp h').elim
    simpa only [partialTime,iteratedDeriv_zero] using aux 0 (Nat.zero_le _)
  filter_upwards [(ha _).continuousAt.eventually_ne hz] with p hp h'
  exact (hp h').elim
end

/-! ## Local uniqueness for contacts detected by analytic functions

Any finite subset of a countable catalogue can be used to detect
contacts. A graph selected by one equation also isolates the zeros
of all the other nontrivial equations that meet it. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
variable {n : ℕ}

/-- An equation from the catalogue supplies a local graph at every
zero. All vanishing tests persist on the graph and every nontrivial
test has only this one possible root in a neighborhood. -/
theorem ae_charts {ι : Type} [Countable ι] (f : ι → Fields n × ℝ → ℝ)
    (ha : ∀ i p, AnalyticAt ℝ (f i) p) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, (∃ i, (∃ p, f i p ≠ 0) ∧ f i (x,t)=0) →
      ∃ g : Fields n → ℝ, AnalyticAt ℝ g x ∧ g x=t ∧
        (∀ i, f i (x,t)=0 → ∀ᶠ y in 𝓝 x, f i (y,g y)=0) ∧
        (∀ i, (∃ p, f i p ≠ 0) → ∀ᶠ p in 𝓝 (x,t), f i p=0 → g p.1=p.2) := by
  choose C hC hgraph using fun i => charts (f i)
  let G := ⋃ i, C i
  letI : Countable G := (countable_iUnion hC).to_subtype
  have h₁ := ae_all_iff.mpr fun g : G =>
    ae_all_iff.mpr fun i => ae_germ (fun y => f i (y,g.val y))
  have h₂ := ae_all_iff.mpr fun g : G =>
    ae_all_iff.mpr fun i => ae_isolation (f i) (ha i) g.val
  filter_upwards [h₁,h₂,ae_all_iff.mpr (fun i => ae_slice (ha i))] with x h h' hs t ht
  obtain ⟨i,hn,hz⟩ := ht
  obtain ⟨g,hg,hga,he⟩ := hgraph i x t (ha i _) hz (hs i hn t)
  let b : G := ⟨g,mem_iUnion.mpr ⟨i,hg⟩⟩
  subst t
  refine ⟨g,hga,rfl,?_,fun j hj => h' b j hga hj⟩
  intro j hj
  exact h b j ((ha j (x,g x)).comp (f:=fun y => (y,g y)) (analyticAt_id.prod hga)) hj
end

#print axioms ae_germ
#print axioms ae_slice
#print axioms charts
#print axioms ae_isolation
#print axioms ae_charts
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates

/-! ## Persistence and isolation of a circuit-distance level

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
    have hf : ∃ᶠ y in 𝓝 x, D y ≠ (r:ℝ) := fun h' => he (h'.mono fun _ hy => not_not.mp hy)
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
  a < v ∧ d (x,v)=r ∧ ∀ t ∈ Ico a v, d (x,t) ≠ r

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
  have hm : IsLeast {t : ℝ | 0 ≤ t ∧ ((x,a),t) ∈ Z} (G (x,a)) := by
    refine ⟨⟨hp.le,?_⟩,?_⟩
    · change d (x,a+G (x,a)) = r
      rw [show a+G (x,a)=g x from he (x,a),h.2.1]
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
  have hl : IsLeast {u : ℝ | 0 ≤ u ∧ (p,u) ∈ Z} (T p) := firstClosed_least hZ p hp'.le hz'
  have first : First d r p.1 p.2 (p.2+T p) := by
    refine ⟨lt_add_of_pos_right _ ht₀,hl.1.2,?_⟩
    intro u hu hu'
    have hh' : (p,u-p.2) ∈ Z := by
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

/-! ## Analyticity of first passages on the physical field space

The crossing height and the return height are kept fixed. All
fields and the return origin may vary simultaneously. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
noncomputable section
open Set Matrix MeasureTheory Filter Topology Metric
open scoped Matrix.Norms.L2Operator
open PrescribedTimes PrecisionReturns PhaseBoundary.FiniteCertificates
variable {n : ℕ}
open private numberedGenerator_smul from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.WindowEvent

abbrev X (n : ℕ) := PrefixIndex n → ℝ

def motion (n : ℕ) (z : X n × ℝ) := unitaryEvolution (numberedGenerator n z.1) z.2

private theorem analytic_motion (n : ℕ) (z : X n × ℝ) : AnalyticAt ℝ (motion n) z := by
  letI : CStarAlgebra (Register (n+2)) := {}
  letI : NormedAlgebra ℚ (Register (n+2)) := NormedAlgebra.restrictScalars ℚ ℂ _
  let A : X n →ₗ[ℝ] Register (n+2) := {
    toFun := numberedGenerator n
    map_add' := by
      intro x y
      simp only [numberedGenerator,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      rw [RingHom.id_apply,numberedGenerator_smul]
      ext i j
      rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul] }
  have hA : AnalyticAt ℝ (fun p : X n × ℝ => numberedGenerator n p.1) z :=
    (A.toContinuousLinearMap.analyticAt _).comp (f:=Prod.fst) analyticAt_fst
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp
    (f:=fun p : X n × ℝ => p.2 • ((-Complex.I) • numberedGenerator n p.1))
    (analyticAt_snd.smul ((analyticAt_const (v := -Complex.I)).smul hA))

/-- Every genuine first contact lifts to a locally analytic absolute
date over an open neighborhood of both the fields and the origin. -/
def Regular (n : ℕ) (x : X n) :=
  ∀ (s : ℕ) (r : ℚ), 0 < (r:ℝ) → ∀ a v : ℝ,
    First (error (motion n) s) r x a v →
    ∃ g : X n → ℝ, AnalyticAt ℝ g x ∧ g x=v ∧
      ∀ᶠ p in 𝓝 (x,a), First (error (motion n) s) r p.1 p.2 (g p.1)

theorem regular_ae (n : ℕ) : ∀ᵐ x ∂volume, Regular n x :=
  ae_first (U:=motion n) (analytic_motion n)

private theorem First.unique {m : ℕ} {d : Fields m × ℝ → ℝ} {r a u v : ℝ} {x : Fields m}
    (hu : First d r x a u) (hv : First d r x a v) : u=v :=
  le_antisymm (le_of_not_gt fun h => hu.2.2 _ ⟨hv.1.le,h⟩ hv.2.1)
    (le_of_not_gt fun h => hv.2.2 _ ⟨hu.1.le,h⟩ hu.2.1)

private theorem below (j : ℕ) {x : X n} {r v : ℝ}
    (h : First (error (motion n) j) r x 0 v) (h₀ : pathGateDistance n j x 0 < r) :
    crossingOrigin n j r x=v := by
  apply crossingOrigin_eq_of_first h.1.le h.2.1
  intro t ht
  by_contra! hle
  have hc : Continuous (pathGateDistance n j x) :=
    (continuous_distance n j).comp (f:=fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id)
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc ht.1 hc.continuousOn ⟨h₀.le,hle⟩
  exact h.2.2 w ⟨hw.1,hw.2.trans_lt ht.2⟩ he

theorem Regular.crossing {x : X n} (hx : Regular n x) (j : ℕ) {r : ℚ} (hr : 0 < (r:ℝ))
    {v : ℝ} (hv : 0 < v) (he : pathGateDistance n j x v=(r:ℝ))
    (hp : ∀ t ∈ Ico 0 v, pathGateDistance n j x t < (r:ℝ)) :
    AnalyticAt ℝ (crossingOrigin n j r) x := by
  obtain ⟨g,hg,_,h⟩ := hx j r hr 0 v ⟨hv,he,fun t ht => (hp t ht).ne⟩
  have hc : Continuous (fun y : X n => pathGateDistance n j y 0) :=
    (continuous_distance n j).comp (f:=fun y => (y,0)) (continuous_id.prodMk continuous_const)
  have ha : Tendsto (fun y : X n => (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  apply hg.congr
  filter_upwards [ha.eventually h,hc.continuousAt.eventually
    (gt_mem_nhds (hp 0 ⟨le_rfl,hv⟩))] with y hy hy'
  exact (below j hy hy').symm

def visit (n s : ℕ) (e : ℝ) (x : X n) (a : ℝ) :=
  firstVisit (prefixGenerator n x) a s e

private theorem hit {x : X n} {s : ℕ} {r a : ℝ} (hr : 0 < r)
    (hout : r < pathGateDistance n s x a) :
    First (error (motion n) s) r x a (visit n s r x a) := by
  obtain ⟨ha,hv,hp⟩ := firstVisit_left_contact (prefixGenerator n x) s a hr hout
  refine ⟨ha,hv,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact hout.ne'
  exact (hp _ ⟨h,ht.2⟩).ne'

theorem Regular.entry {x : X n} (hx : Regular n x) (s : ℕ) {r : ℚ}
    (hr : 0 < (r:ℝ)) {a : ℝ} (hout : (r:ℝ) < pathGateDistance n s x a) :
    ∃ g : X n → ℝ, AnalyticAt ℝ g x ∧
      ∀ᶠ p in 𝓝 (x,a), visit n s r p.1 p.2=g p.1 := by
  obtain ⟨g,hg,_,h⟩ := hx s r hr a _ (hit hr hout)
  refine ⟨g,hg,?_⟩
  have ha : ∀ᶠ p in 𝓝 (x,a), (r:ℝ) < pathGateDistance n s p.1 p.2 :=
    (continuous_distance n s).continuousAt.eventually (lt_mem_nhds hout)
  filter_upwards [ha,h] with p hp he
  exact First.unique (hit hr hp) he
end

/-! ## Both first dates on a frozen Gaussian chain

The return origin is recomputed at every nearby field. The same
absolute first date also works when the old crossing is kept fixed. -/

noncomputable section
open Set Matrix MeasureTheory Filter Topology Metric
open scoped Matrix.Norms.L2Operator
open PrescribedTimes PrecisionReturns PhaseBoundary.FiniteCertificates
variable {n : ℕ}

abbrev initial (n : ℕ) := crossingOrigin n (nearHilbertContinuousCircuitBudget (n+2)) (9/80)
def absolute (n s : ℕ) (x : X n) := visit n s (1/10) x (initial n x)

theorem regular_prefixes :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ n : ℕ,
      Regular n (fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)) := by
  apply ae_all_iff.mpr
  intro n
  have hac : centredProductGaussian (PrefixIndex n) 1 ≪ volume := by
    simpa only [centredProductGaussian] using productGaussian_absolutelyContinuous
      (Fintype.card (ChainLabel (n+2))) one_ne_zero (fun _ => 0)
  exact (gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae
    (hac.ae_le (regular_ae n))

theorem start {x : X n} (hx : Regular n x) {j : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (he : pathGateDistance n j x σ=9/80)
    (hp : ∀ t ∈ Ico 0 σ, pathGateDistance n j x t < 9/80) :
    AnalyticAt ℝ (crossingOrigin n j (9/80)) x := by
  have hh : ((9/80:ℚ):ℝ)=9/80 := by norm_num
  rw [←hh]
  exact hx.crossing j (by rw [hh]; norm_num) hσ (he.trans hh.symm) (fun t ht => (hp t ht).trans_eq hh.symm)

private theorem returned {x : X n} (hx : Regular n x)
    (hi : AnalyticAt ℝ (initial n) x) (s : ℕ)
    (hout : 1/10 < pathGateDistance n s x (initial n x)) :
    AnalyticAt ℝ (absolute n s) x ∧
    AnalyticAt ℝ (crossingWait n (nearHilbertContinuousCircuitBudget (n+2)) s) x ∧
    ∀ᶠ p in 𝓝 (x,initial n x), visit n s (1/10) p.1 p.2 = absolute n s p.1 := by
  have hh : ((1/10:ℚ):ℝ)=1/10 := by norm_num
  obtain ⟨g,hg,he⟩ := hx.entry s (r:=1/10) (by rw [hh]; norm_num) (hh.trans_lt hout)
  rw [hh] at he
  have ha : absolute n s =ᶠ[𝓝 x] g :=
    (continuousAt_id.prodMk hi.continuousAt).tendsto.eventually he
  have hb : AnalyticAt ℝ (absolute n s) x := hg.congr ha.symm
  refine ⟨hb,hb.sub hi,?_⟩
  filter_upwards [he,continuousAt_fst.tendsto.eventually ha] with p hp hp'
  exact hp.trans hp'.symm

/-- Almost surely on every sufficiently long prefix, both dates
and every corresponding elapsed wait are analytic in all fields.
Moving the origin a little independently of the fields leaves the
absolute first visit unchanged. -/
theorem gaussian_stable_dates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let P := nearHilbertContinuousCircuitBudget (n+2)
      let x := fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
      0 < initial n x ∧ AnalyticAt ℝ (initial n) x ∧
      ∀ s ≤ P, 0 < crossingWait n P s x ∧ AnalyticAt ℝ (absolute n s) x ∧
        AnalyticAt ℝ (crossingWait n P s) x ∧
        ∀ᶠ p in 𝓝 (x,initial n x), visit n s (1/10) p.1 p.2 = absolute n s p.1 := by
  filter_upwards [regular_prefixes,LocalPatches.gaussian_first_crossing_local_width] with ω hr hw
  filter_upwards [hw] with k hk n P x
  obtain ⟨σ,hσ,he,hp,_⟩ := hk
  have hw' : 0 ≤ LocalPatches.localCrossingWidth (n+2) := by unfold LocalPatches.localCrossingWidth; positivity
  have hs := hw'.trans_lt hσ
  have hH : numberedGenerator n x = pathHamiltonian (pathPauliDisorderShell ω n) :=
    numberedGenerator_shell _
  have hd : pathGateDistance n P x σ=9/80 := by
    rw [pathGateDistance,hH]
    exact he
  have hb (t : ℝ) (ht : t ∈ Ico 0 σ) : pathGateDistance n P x t < 9/80 := by
    rw [pathGateDistance,hH]
    exact hp t ht
  have hi : AnalyticAt ℝ (initial n) x := start (hr n) hs hd hb
  have hσ' : initial n x=σ := crossingOrigin_eq_of_first hs.le hd hb
  refine ⟨hs.trans_eq hσ'.symm,hi,?_⟩
  intro s hsp
  have hout : 1/10 < pathGateDistance n s x (initial n x) := by
    rw [hσ']
    by_contra! h
    obtain ⟨z,hz,C,hC,herr⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ s _).mpr h
    have h' : pathGateDistance n P x σ ≤ 1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp ⟨z,hz,C,hC.trans hsp,herr⟩
    rw [hd] at h'
    norm_num at h'
  have ha := (firstVisit_left_contact (prefixGenerator n x) s (initial n x)
    (by norm_num : (0:ℝ) < 1/10) hout).1
  exact ⟨sub_pos.mpr ha,returned (hr n) hi s hout⟩
end

#print axioms regular_ae
#print axioms Regular.crossing
#print axioms Regular.entry
#print axioms gaussian_stable_dates
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
