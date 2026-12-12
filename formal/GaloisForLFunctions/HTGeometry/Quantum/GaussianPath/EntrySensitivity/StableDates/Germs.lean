import GaloisForLFunctions.HTGeometry.LocalAnalyticNullPreimage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.MultipleRoots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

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
    exact ⟨r,hr,measure_mono_null (fun _ hy => ⟨hy.1,hy.2.2.1⟩) h⟩
  choose r hr hz using local_null
  let U (x : Z) := ball x.val (r x)
  have hcov : Z ⊆ ⋃ x : Z, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨I,hI,hcover⟩ := (IsLindelof.of_coe (s:=Z)).elim_countable_subcover U
    (fun _ => isOpen_ball) hcov
  have hn : volume Z=0 := by
    apply measure_mono_null _ ((measure_biUnion_null_iff hI).mpr fun i _ => hz i)
    intro x hx
    obtain ⟨i,hi,hu⟩ := by simpa only [mem_iUnion,exists_prop] using hcover hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hu,hx⟩⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx ha h
  by_contra he
  exact hx ⟨ha,h,he⟩

/-- A single parameter slice witnesses nontriviality for almost
every field. No countability assumption on the dates is needed. -/
theorem ae_slice {f : Fields n × ℝ → ℝ} (ha : ∀ p, AnalyticAt ℝ f p) :
    ∀ᵐ x ∂volume, (∃ p, f p≠0) → ∀ t : ℝ, ∃ᶠ v in 𝓝 t, f (x,v)≠0 := by
  by_cases h : ∃ p, f p≠0
  · obtain ⟨⟨y,s⟩,hs⟩ := h
    let F (x : Fields n) := f (x,s)
    have hF : AnalyticOnNhd ℝ F univ :=
      fun x _ => (ha (x,s)).comp (f:=fun z : Fields n => (z,s)) (analyticAt_id.prod analyticAt_const)
    filter_upwards [ae_germ F] with x hx _ t he
    have hne : ∀ᶠ v in 𝓝 t, ¬f (x,v)≠0 := not_not.mp he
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
      f p=0 → fderiv ℝ f p (0,1)≠0 → ∃ g∈G, AnalyticAt ℝ g p.1 ∧ g p.1=p.2 := by
  classical
  let Z := {p : Fields n × ℝ | AnalyticAt ℝ f p ∧ f p=0 ∧ fderiv ℝ f p (0,1)≠0}
  choose g hg using fun p : Z => date_chart p.property.1 p.property.2.1 p.property.2.2
  let U (p : Z) := {q : Fields n × ℝ | AnalyticAt ℝ (g p) q.1 ∧ (f q=0 → g p q.1=q.2)}
  obtain ⟨I,hI,hcover⟩ := (IsLindelof.of_coe (s:=Z)).elim_nhds_subcover'
    (fun p hp => U ⟨p,hp⟩) (fun p hp => hg ⟨p,hp⟩)
  letI : Countable I := hI.to_subtype
  refine ⟨range (fun i : I => g i.val),countable_range _,?_⟩
  intro p hf hz hd
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (show p∈Z from ⟨hf,hz,hd⟩))
  obtain ⟨hi,hu⟩ := mem_iUnion.mp hj
  exact ⟨g j,⟨⟨j,hi⟩,rfl⟩,hu.1,hu.2 hz⟩

theorem time_order {f : Fields n × ℝ → ℝ} {x : Fields n} {t : ℝ}
    (hf : AnalyticAt ℝ f (x,t)) (hz : f (x,t)=0) (hn : ∃ᶠ u in 𝓝 t, f (x,u)≠0) :
    ∃ m : ℕ, (∀ j≤m, partialTime j f (x,t)=0) ∧ partialTime (m+1) f (x,t)≠0 := by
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
      (∃ᶠ u in 𝓝 t, f (x,u)≠0) → ∃ g∈G, AnalyticAt ℝ g x ∧ g x=t := by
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
  have h₁ : |p.2-t|<r := by simpa only [Real.dist_eq] using hp.2
  have h₂ : |g p.1-t|<r := by simpa only [mem_ball,Real.dist_eq] using hp'
  let F (u : ℝ) := f (p.1,u)
  have hF : Continuous F := hc.comp (continuous_const.prodMk continuous_id)
  have eq (u : ℝ) (hu : |u-t|<r) (hd' : deriv F u=0) : g p.1=u := by
    have hm : (p.1,u)∈ball (x,t) r := by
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
    ∀ᵐ x ∂volume, AnalyticAt ℝ g x → (∃ p, f p≠0) →
      ∀ᶠ p in 𝓝 (x,g x), f p=0 → g p.1=p.2 := by
  let B (j : ℕ) (y : Fields n) := partialTime j f (y,g y)
  have hA (j : ℕ) (p) := analytic_time j (ha p)
  have hC (j : ℕ) : Continuous (partialTime j f) :=
    continuous_iff_continuousAt.mpr fun p => (hA j p).continuousAt
  filter_upwards [ae_all_iff.mpr (fun j => ae_germ (B j)),ae_slice ha] with x hx hs hg hn
  by_cases hz : f (x,g x)=0
  · obtain ⟨m,hj,hm⟩ := time_order (ha _) hz (hs hn (g x))
    have aux (j : ℕ) (h : j≤m+1) :
        ∀ᶠ p in 𝓝 (x,g x), partialTime j f p=0 → g p.1=p.2 := by
      induction j, h using Nat.decreasingInduction with
      | self =>
        filter_upwards [(hC (m+1)).continuousAt.eventually_ne hm] with p hp h'
        exact (hp h').elim
      | of_succ j h ih =>
        have ha' : AnalyticAt ℝ (B j) x :=
          (hA j _).comp (f:=fun z => (z,g z)) (analyticAt_id.prod hg)
        apply step _ _ (hC j) hg.continuousAt rfl (hx j ha' (hj j (by omega)))
        simpa only [partialTime,iteratedDeriv_succ] using ih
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
    ∀ᵐ x ∂volume, ∀ t : ℝ, (∃ i, (∃ p, f i p≠0) ∧ f i (x,t)=0) →
      ∃ g : Fields n → ℝ, AnalyticAt ℝ g x ∧ g x=t ∧
        (∀ i, f i (x,t)=0 → ∀ᶠ y in 𝓝 x, f i (y,g y)=0) ∧
        (∀ i, (∃ p, f i p≠0) → ∀ᶠ p in 𝓝 (x,t), f i p=0 → g p.1=p.2) := by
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
