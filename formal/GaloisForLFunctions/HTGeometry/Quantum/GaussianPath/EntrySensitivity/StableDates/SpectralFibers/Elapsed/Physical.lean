import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Elapsed.Chart

/-! # Two free directions beyond the fixed energy readings -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Filter Set MeasureTheory Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
open SpectralJets.IsospectralFrames
open private ae_packet contact_iff from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Packets
variable {k r : ℕ}
variable {p v w : Couplings k} {f g : Couplings k → ℝ}
variable {M : Fields r →L[ℝ] Couplings k} {c : ListOf k r}

/-- Each independent pair of additional charges has independent
derivatives when the original readings are kept fixed. -/
def Pairs (M : Fields r →L[ℝ] Couplings k) (v w : Couplings k)
    (c : ListOf k r) (p : Couplings k) :=
  ∀ m n : Charges k, Charge m → Charge n → independentModConstants (prepend m (prepend n c)) →
    Regular (augment (augment M w) v) (pack (rowValue m) (pack (rowValue n) (observe c))) p

private theorem choose_plane (hs : Simple p) (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hf₀ : f p≠0) (hg₀ : g p≠0)
    (hr : Regular M (observe c) p) (hd : Detects (augment M v) p c) (hp : Pairs M v w c p)
    (hl : ¬Seen M v w (observe c) p (fun x => g x-f x)) :
    ∃ t : ℝ, Detects (augment M (v+t • w)) p c ∧
      Distinguishes (augment M (v+t • w)) c f g p := by
  have hh := analytic_observe c hs
  obtain ⟨t,ht⟩ := generic_combo hh hr v w (test f g)
  have hu i := ht i (analytic_test hs hf hg i)
  refine ⟨t,?_,?_⟩
  · intro m hm hm'
    exact hu (none,m) (.inl (hd m hm hm'))
  intro m n hm hn hi
  have he := seen_action hh hr hf hg (row_analytic m hs) (row_analytic n hs)
    hf₀ hg₀ (hd m hm.1 hm.2) (hp m n hm hn hi) hl
  exact he.imp (hu (some false,m)) (hu (some true,n))

def LocalEquation (f : Couplings k → ℝ) (p : Couplings k) :=
  ∃ l : Levels k, ∃ q : Test l, (∃ i, amp q i p≠0) ∧
    ∀ᶠ y in 𝓝 p, Contact (amp q) (rate q) f y

private theorem local_equation (f : Couplings k → ℝ) :
    ∀ᵐ x ∂volume, Simple x → AnalyticAt ℝ f x → Equation x (f x) → LocalEquation f x := by
  letI : Countable (Parameters (Fintype.card (ChainLabel (k+3)))) :=
    AddMonoidAlgebra.coeff_injective.countable
  letI (l : Levels k) : Countable (Test l) := AddMonoidAlgebra.coeff_injective.countable
  have ha := ae_all_iff.mpr fun l : Levels k => ae_all_iff.mpr (ae_packet f l)
  filter_upwards [ha] with x hh hs hf he
  obtain ⟨l,hl⟩ := he
  obtain ⟨q,⟨i,hi,hne⟩,hz⟩ : ∃ q : Test l,
      (∃ i ∈ q.support, complexParameterEval x (q.coeff i) ≠ 0) ∧
      q.eval₂ (complexParameterEval x) (phases l x (f x))=0 := by
    by_contra! hn
    exact hl (independent_of_parameter_polynomials _ _ hn)
  refine ⟨l,q,⟨⟨i,hi⟩,?_⟩,hh l q hs hf ((contact_iff q f x).mpr hz)⟩
  exact fun h => hne ((congrArg Complex.ofReal h).trans Complex.ofReal_zero)

/-- At least one of two fixed square restrictions detects the delay.
The auxiliary tilted plane can depend on both endpoint equations. -/
theorem delay_rank (M : Fields r →L[ℝ] Couplings k) (v w : Couplings k)
    (f g : Couplings k → ℝ) (hc : FreeOfCharges c) :
    ∀ᵐ x ∂volume, Simple x → Regular M (observe c) x →
      Detects (augment M v) x c → Pairs M v w c x →
      AnalyticAt ℝ f x → AnalyticAt ℝ g x → f x≠0 → g x≠0 → g x-f x≠0 →
      Equation x (f x) → Equation x (g x) → Seen M v w (observe c) x (fun y => g y-f y) := by
  let L := pack (fun y => g y-f y) (observe c)
  filter_upwards [local_equation f,local_equation g,ae_regular_or_absent (augment M v) L,
    ae_regular_or_absent (augment M w) L] with x h₁ h₂ h₃ h₄ hs hr hd hp hf hg hfn hgn hδ hef heg
  obtain ⟨_,q,hq,hq'⟩ := h₁ hs hf hef
  obtain ⟨_,s,hs₀,hs'⟩ := h₂ hs hg heg
  by_contra hl
  obtain ⟨t,hdt,htt⟩ := choose_plane hs hf hg hfn hgn hr hd hp hl
  have hh := analytic_observe c hs
  have ha : AnalyticAt ℝ L x := analytic_pack (hg.sub hf) hh
  apply rank_near hc hs hf hg hδ hdt htt hq hs₀ hq' hs'
  filter_upwards [h₃ ha (fun h => hl (.inl h)),h₄ ha (fun h => hl (.inr h)),
    hh.eventually_analyticAt,(hg.sub hf).eventually_analyticAt,regular_near M _ hh hr]
    with y hv hw hh' ha' hr'
  exact combo_fails hh' hr' ha' hv hw t

/-- A test may read any function invariant under translations in the
hidden directions, including the other couplings themselves. -/
def Avoids (M : Fields r →L[ℝ] Couplings k) (v w : Couplings k)
    (c : ListOf k r) (N : Set (Couplings k × Fields (r+1))) (x : Couplings k) (t : ℝ) :=
  ∀ᵐ u ∂volume, ∀ᵐ y ∂volume,
    (x+augment M v u+augment M w y, Fin.cons t (observe c x)) ∉ N

private theorem two_planes (B C : Plane k r) (Y : Couplings k → Fields (r+1))
    {N : Set (Couplings k × Fields (r+1))} (hn : MeasurableSet N) (hz : volume N=0) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ Y x → Regular B Y x →
      ∀ᵐ u ∂volume, ∀ᵐ y ∂volume, (x+B u+C y,Y x) ∉ N := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Couplings k × Fields (r+1))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let Q (x : Couplings k × Fields (r+1)) := ∀ᵐ y ∂volume, (x.1+C y,x.2) ∉ N
  have hQ : ∀ᵐ x ∂volume, Q x := by
    let F : (Couplings k × Fields (r+1)) × Fields (r+1) → Couplings k × Fields (r+1) :=
      fun z => (z.1.1+C z.2,z.1.2)
    have hF : Continuous F := (continuous_fst.fst.add (C.continuous.comp continuous_snd)).prodMk
      continuous_fst.snd
    apply (Measure.ae_ae_comm (p:=fun x y => (x.1+C y,x.2) ∉ N)
      ((hn.preimage hF.measurable).compl)).mpr
    refine .of_forall fun y =>
      (measure_eq_zero_iff_ae_notMem.mp
        ((measure_preimage_add_right volume (C y,(0:Fields (r+1))) N).trans hz)).mono ?_
    rintro ⟨z,u⟩ hu
    change (z+C y,u+0) ∉ N at hu
    rwa [add_zero] at hu
  have h₁ : volume {x | ¬Q x}=0 := ae_iff.mp hQ
  filter_upwards [ae_regular_test B Y h₁] with x hx ha hr
  exact (hx ha hr).mono fun u hu => not_not.mp hu

theorem delay_test (M : Fields r →L[ℝ] Couplings k) (v w : Couplings k)
    (f g : Couplings k → ℝ) (hc : FreeOfCharges c)
    {N : Set (Couplings k × Fields (r+1))} (hz : volume N=0) :
    ∀ᵐ x ∂volume, Simple x → Regular M (observe c) x →
      Detects (augment M v) x c → Pairs M v w c x →
      AnalyticAt ℝ f x → AnalyticAt ℝ g x → f x≠0 → g x≠0 → g x-f x≠0 →
      Equation x (f x) → Equation x (g x) → Avoids M v w c N x (g x-f x) := by
  let B := augment M v
  let C := augment M w
  let Y := pack (fun y => g y-f y) (observe c)
  let N' := toMeasurable volume N
  have hn : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hn' : volume N'=0 := (measure_toMeasurable _ _).trans hz
  filter_upwards [delay_rank M v w f g hc,two_planes B C Y hn hn',two_planes C B Y hn hn']
    with x h₀ h₁ h₂ hs hr hd hp hf hg hfn hgn hδ hef heg
  have ha : AnalyticAt ℝ Y x := analytic_pack (hg.sub hf) (analytic_observe _ hs)
  have h : ∀ᵐ u ∂volume, ∀ᵐ y ∂volume, (x+B u+C y,Y x) ∉ N' := by
    rcases h₀ hs hr hd hp hf hg hfn hgn hδ hef heg with hb|hc'
    · exact h₁ ha hb
    let F : Fields (r+1) × Fields (r+1) → Couplings k × Fields (r+1) :=
      fun z => (x+B z.1+C z.2,Y x)
    have hF : Continuous F := ((continuous_const.add (B.continuous.comp continuous_fst)).add
      (C.continuous.comp continuous_snd)).prodMk continuous_const
    apply (Measure.ae_ae_comm (p:=fun u y => (x+B u+C y,Y x) ∉ N')
      ((hn.preimage hF.measurable).compl)).mpr
    filter_upwards [h₂ ha hc'] with y hy
    exact hy.mono fun u hu => by rwa [add_right_comm]
  exact h.mono fun _ hu => hu.mono fun _ hy hbad => hy (subset_toMeasurable _ _ hbad)

#print axioms delay_rank
#print axioms delay_test
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed

/-! ## Elapsed waits with the spectral readings fixed

Expose all couplings outside m+2 dimer directions and m mixtures
of the ordered energy levels. Each original elapsed wait retains
a density when no integral relative action has been exposed. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Set Filter MeasureTheory Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
open SpectralJets.IsospectralFrames PathMonodromy.Dimers
open PrescribedTimes
open private unitDir from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Differential
open private some_charge from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Packets
variable {k r : ℕ}

def sensors (a : Fin r → Sensor (k+1)) := directions (axis (k+1) ∘ a)

def site (j : Sensor (k+1)) : Couplings k := unitDir (axis (k+1) j)

private theorem sensors_cons (a : Fin r → Sensor (k+1)) (v : Sensor (k+1)) :
    sensors (Fin.cons v a)=augment (sensors a) (site v) := by
  apply ContinuousLinearMap.ext
  intro y
  change (∑ i : Fin (r+1), y i • site ((Fin.cons v a : Fin (r+1) → Sensor (k+1)) i))=
    y 0 • site v + (∑ i : Fin r, y i.succ • site (a i))
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem regular_list {a : Fin r → Sensor (k+1)} (ha : Function.Injective a)
    {c : ListOf k r} (hc : independentModConstants c) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, Regular (sensors a) (observe c) (sample k ω) := by
  obtain ⟨p,hp,hf⟩ := paired_witness a ha
  filter_upwards [simple_prefix,gaussian_pairing k (words a) c hc p hp hf] with ω hs hω
  obtain ⟨A,hA,hi⟩ := submersion_readings _ (hs k) (axis (k+1) ∘ a) c (hω 1)
  unfold Regular observe
  rw [hA.hasFDerivAt.fderiv]
  exact hi

private theorem base_free {c : ListOf k r} (hc : FreeOfCharges c) :
    independentModConstants c := by
  obtain ⟨m,hm,hs⟩ := some_charge k
  intro u he
  have h := hc m hm hs (Fin.cons 0 u) (by
    intro a b
    simpa only [combine,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
      using he a b)
  funext i
  simpa only [Fin.cons_succ,Pi.zero_apply] using congrFun h i.succ

abbrev Layout (k r : ℕ) := Fin (r+2) ↪ Sensor (k+1)

def common (a : Layout k r) (i : Fin r) := a i.succ.succ
def first (a : Layout k r) := site (a 0)
def second (a : Layout k r) := site (a (0:Fin (r+1)).succ)

private theorem both {a : Layout k r} {c : ListOf k r} (hc : FreeOfCharges c) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      Regular (sensors (common a)) (observe c) (sample k ω) ∧
      Detects (augment (sensors (common a)) (first a)) (sample k ω) c ∧
      Pairs (sensors (common a)) (first a) (second a) c (sample k ω) := by
  let s := (0:Fin (r+1)).succ
  let d : Fin (r+1) → Sensor (k+1) := Fin.cons (a 0) (common a)
  have hcommon : Function.Injective (common a) :=
    fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ (a.injective h))
  have hd : Function.Injective d := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [d,Fin.cons_zero,Fin.cons_succ,common,a.injective.eq_iff] <;> omega
  have ht : (Fin.cons (a 0) (Fin.cons (a s) (common a)) : Fin (r+2) → Sensor (k+1))=a := by
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.cons_zero ..
    | succ i =>
      rw [Fin.cons_succ]
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ,s,common]
  have hs : sensors a=augment (augment (sensors (common a)) (second a)) (first a) :=
    (congrArg sensors ht).symm.trans (by rw [sensors_cons,sensors_cons];rfl)
  have hpair (m n : Charges k) : ∀ᵐ ω ∂pathPauliDisorderLaw,
      independentModConstants (prepend m (prepend n c)) →
      Regular (augment (augment (sensors (common a)) (second a)) (first a))
        (pack (rowValue m) (pack (rowValue n) (observe c))) (sample k ω) := by
    by_cases he : independentModConstants (prepend m (prepend n c))
    · have h := regular_list a.injective he
      rw [hs,observe_prepend,observe_prepend] at h
      exact h.mono fun _ hv _ => hv
    exact .of_forall fun _ h => (he h).elim
  have hdet := detect_readings hd hc
  change ∀ᵐ ω ∂pathPauliDisorderLaw, Detects (sensors (Fin.cons (a 0) (common a))) (sample k ω) c at hdet
  rw [sensors_cons] at hdet
  filter_upwards [regular_list hcommon (base_free hc),hdet,
    ae_all_iff.mpr fun m => ae_all_iff.mpr (hpair m)] with ω h₁ h₂ h₃
  exact ⟨h₁,h₂,fun m n _ _ hi => h₃ m n hi⟩

def Waits (a : Layout k r) (c : ListOf k r)
    (N : Set (Couplings k × Fields (r+1))) (x : Couplings k) :=
  ∀ s ≤ nearHilbertContinuousCircuitBudget (k+3),
    Avoids (sensors (common a)) (first a) (second a) c N x
      (crossingWait (k+1) (nearHilbertContinuousCircuitBudget (k+3)) s x)

/-- A conull set of frozen chains works for all budgets through
the original crossing budget, at all sufficiently long prefixes. -/
theorem gaussian_delays {m : ℕ → ℕ} (a : ∀ k, Layout k (m k))
    {c : ∀ k, ListOf k (m k)} (hc : ∀ k, FreeOfCharges (c k))
    {N : ∀ k, Set (Couplings k × Fields (m k+1))} (hN : ∀ k, volume (N k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Waits (a k) (c k) (N k) (sample k ω) := by
  have h (k s : ℕ) := (prefix_density k).ae (delay_test (sensors (common (a k)))
    (first (a k)) (second (a k)) (initial (k+1)) (absolute (k+1) s) (hc k) (hN k))
  filter_upwards [simple_prefix,ae_all_iff.mpr (fun k => both (a:=a k) (hc k)),
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (h k)),gaussian_stable_dates,contact_equations]
    with ω hs hr ht hd he
  filter_upwards [hd,he] with k hk hk' s hsp
  obtain ⟨hp,ha,hb⟩ := hk
  obtain ⟨h₀,h₁,_⟩ := hb s hsp
  have hv : initial (k+1) (sample k ω)<absolute (k+1) s (sample k ω) := sub_pos.mp h₀
  exact ht k s (hs k) (hr k).1 (hr k).2.1 (hr k).2.2 ha h₁ hp.ne'
    (hp.trans hv).ne' h₀.ne' hk'.1 (hk'.2 s hsp)

/-- Each fixed reading can mix two disjoint levels with ratio √2.
The delay still has a conditional density. -/
theorem gaussian_mixed_delays {m : ℕ → ℕ} (a : ∀ k, Layout k (m k))
    (b : ∀ k, Slots k (m k)) {N : ∀ k, Set (Couplings k × Fields (m k+1))}
    (hN : ∀ k, volume (N k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Waits (a k) (mixtures (b k)) (N k) (sample k ω) :=
  gaussian_delays a (fun k => free_mixtures (b k)) hN

#print axioms gaussian_delays
#print axioms gaussian_mixed_delays
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
