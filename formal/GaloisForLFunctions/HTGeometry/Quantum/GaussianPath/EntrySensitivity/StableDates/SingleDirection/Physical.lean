import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SingleDirection.Rotations
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Elapsed.Physical

/-! # Every fixed direction sees each physical first date

A local loss of sensitivity would leave two invisible directions
on a site or a bond. The same two directions detect all independent
pairs of integral charges after spectral monodromy. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
noncomputable section
open Set MeasureTheory Filter Topology
open PrescribedTimes PathMonodromy SpectralJets SpectralJets.IsospectralFrames
variable {k n : ℕ}
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open AlgebraicTimes AlgebraicCurves.ExcursionResonances ExactContacts SpectralFibers
open SpectralFibers.Elapsed
open private unitDir from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Differential
variable {r : ℕ}
abbrev Profile (k : ℕ) := X (k+1) → ℝ

private def noData (k : ℕ) : ListOf k 0 := Fin.elim0
private def zeroMap (k : ℕ) : Fields 0 →L[ℝ] X (k+1) := 0

private theorem free (k : ℕ) : FreeOfCharges (noData k) := by
  let b : Slots k 0 := ⟨fun _ => 0,by
    intro x y _
    cases x with
    | some p => exact Fin.elim0 p.1
    | none =>
      cases y with
      | some p => exact Fin.elim0 p.1
      | none => rfl⟩
  rw [show noData k = mixtures b from funext (fun i => Fin.elim0 i)]
  exact free_mixtures b

private theorem empty_regular (p : X (k+1)) :
    SpectralFibers.Regular (zeroMap k) (observe (noData k)) p :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem tests {ι : Fin r → SingleDirection.Index (k+1)}
    {p : X (k+1)} (hp : Simple p)
    (ht : independentModConstants (pathResponse (k+3) p (fun i => [ι i])))
    (c : ListOf k r) (hc : independentModConstants c) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      SpectralFibers.Regular (directions ι) (observe c) (sample k ω) := by
  filter_upwards [simple_prefix,gaussian_pairing k (fun i => [ι i]) c hc p hp ht] with ω hs hw
  obtain ⟨A,hA,h⟩ := submersion_readings _ (hs k) ι c (hw 1)
  unfold SpectralFibers.Regular observe
  rw [hA.hasFDerivAt.fderiv]
  exact h

private theorem add_axis (p : PathLabel n) (a : Fin r → SingleDirection.Index n) :
    directions (Fin.cons (idx p) a) = augment (directions a) (unit p) := by
  apply ContinuousLinearMap.ext
  intro z
  have he : unitDir (idx p)=unit p := by
    ext i
    simp only [unitDir,unit,Pi.single_apply]
  rw [augment_apply]
  change (∑ i : Fin (r+1), z i • unitDir ((Fin.cons (idx p) a : Fin (r+1) → _) i)) =
    z 0 • unit p+∑ j : Fin r, z j.succ • unitDir (a j)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,he]

private theorem dirs_nil (k : ℕ) :
    directions (Fin.elim0 : Fin 0 → SingleDirection.Index (k+1))=zeroMap k := by
  ext z
  change (∑ i : Fin 0, z i • unitDir (Fin.elim0 i))=0
  exact Finset.sum_of_isEmpty _

private theorem left_probe {p : X (k+1)} {a b : PathLabel (k+1)}
    (h : independentModConstants (pathResponse (k+3) p
      (fun i => [axes (idx a) (idx b) i]))) :
    independentModConstants (pathResponse (k+3) p
      (fun i => [(Fin.cons (idx a) Fin.elim0 : Fin 1 → _) i])) := by
  intro u hu
  have h₀ := h (Fin.cons (u 0) (0 : Fields 1)) (by
    intro x y
    have ht := hu x y
    simp only [combine,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Fin.cons_zero,Fin.cons_succ] at ht
    simp only [combine,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,zero_mul]
    exact ht)
  funext i
  have hx := congrFun h₀ 0
  rw [Subsingleton.elim i 0]
  exact hx

private theorem axes_rank {a b : PathLabel (k+1)} (h : Detectable a b) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      Detects (augment (zeroMap k) (unit a)) (sample k ω) (noData k) ∧
      Pairs (zeroMap k) (unit a) (unit b) (noData k) (sample k ω) := by
  obtain ⟨p,hp,ht⟩ := h
  have h₁ (m : Charges k) : ∀ᵐ ω ∂pathPauliDisorderLaw, Charge m →
      SpectralFibers.Regular (augment (zeroMap k) (unit a))
        (pack (rowValue m) (observe (noData k))) (sample k ω) := by
    by_cases hm : Charge m
    · have h := tests hp (left_probe (a:=a) (b:=b) ht)
        (prepend m (noData k)) (free k m hm.1 hm.2)
      rw [add_axis,dirs_nil,observe_prepend] at h
      exact h.mono fun _ hx _ => hx
    exact .of_forall fun _ h => (hm h).elim
  have h₂ (m n : Charges k) : ∀ᵐ ω ∂pathPauliDisorderLaw,
      independentModConstants (prepend m (prepend n (noData k))) →
      SpectralFibers.Regular (augment (augment (zeroMap k) (unit b)) (unit a))
        (pack (rowValue m) (pack (rowValue n) (observe (noData k)))) (sample k ω) := by
    by_cases he : independentModConstants (prepend m (prepend n (noData k)))
    · have h := tests hp ht _ he
      unfold axes at h
      rw [add_axis,add_axis,dirs_nil,observe_prepend,observe_prepend] at h
      exact h.mono fun _ hx _ => hx
    exact .of_forall fun _ h => (he h).elim
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr fun m => ae_all_iff.mpr (h₂ m)]
    with ω h h' using ⟨fun m hm h₀ => h m ⟨hm,h₀⟩,fun m n _ _ => h' m n⟩

private theorem one_rank {p v : X (k+1)} {f : Profile k}
    (hs : Simple p) (hf : AnalyticAt ℝ f p) :
    SpectralFibers.Regular (augment (zeroMap k) v) (pack f (observe (noData k))) p ↔
      fderiv ℝ f p v≠0 := by
  have h := adjusted (analytic_observe (noData k) hs) (empty_regular p) hf (v:=v) (a:=0)
    (Subsingleton.elim _ _)
  rwa [map_zero,sub_zero] at h

private theorem motion {f : Profile k} (v : X (k+1)) :
    ∀ᵐ p ∂volume, AnalyticAt ℝ f p → fderiv ℝ f p v=0 → v ∈ silent f p := by
  filter_upwards [ae_germ (fun x => fderiv ℝ f x v)] with p h ha
  exact h (((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.fderiv)

def Sensitive (p : X (k+1)) (f : Profile k) (v : X (k+1)) := fderiv ℝ f p v≠0

private theorem sees_date {f : Profile k} (hi : Invariant f) {v : X (k+1)} (hv : v≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, let x := sample k ω;
      AnalyticAt ℝ f x → f x≠0 → Equation x (f x) → Sensitive x f v := by
  have ha (a b : PathLabel (k+1)) : ∀ᵐ ω ∂pathPauliDisorderLaw, Detectable a b →
      Detects (augment (zeroMap k) (unit a)) (sample k ω) (noData k) := by
    by_cases h : Detectable a b
    · exact (axes_rank h).mono fun _ h' _ => h'.1
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [simple_prefix,(prefix_density k).ae (motion (f:=f) v),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (ha a)),
    ae_all_iff.mpr fun a => (prefix_density k).ae (ae_full_rank
      (augment (zeroMap k) (unit a)) (noData k) f)] with ω hs h ht hr hf hn he
  intro hzero
  obtain ⟨a,b,hd,hu,_⟩ := two_silent hi hf (h hf hzero) hv
  have hw := hr a (hs k) (ht a b hd) hf hn he
  exact (one_rank (hs k) hf).mp hw (Filter.Eventually.self_of_nhds hu)

private theorem sees_wait {f g : Profile k} (hi : Invariant f) (hj : Invariant g)
    {v : X (k+1)} (hv : v≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, let x := sample k ω;
      AnalyticAt ℝ f x → AnalyticAt ℝ g x → f x≠0 → g x≠0 → g x-f x≠0 →
      Equation x (f x) → Equation x (g x) → Sensitive x (fun y => g y-f y) v := by
  let d := fun y => g y-f y
  have hd : Invariant d := by intro F x; dsimp only [d]; rw [hi,hj]
  have ha (a b : PathLabel (k+1)) : ∀ᵐ ω ∂pathPauliDisorderLaw, Detectable a b →
      Simple (sample k ω) →
      AnalyticAt ℝ f (sample k ω) → AnalyticAt ℝ g (sample k ω) →
      f (sample k ω)≠0 → g (sample k ω)≠0 → d (sample k ω)≠0 →
      Equation (sample k ω) (f (sample k ω)) → Equation (sample k ω) (g (sample k ω)) →
      Seen (zeroMap k) (unit a) (unit b) (observe (noData k)) (sample k ω) d := by
    by_cases h : Detectable a b
    · filter_upwards [axes_rank h,(prefix_density k).ae
        (delay_rank (zeroMap k) (unit a) (unit b) f g (free k))] with ω hw hr _ hs'
      exact hr hs' (empty_regular _) hw.1 hw.2
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [simple_prefix,(prefix_density k).ae (motion (f:=d) v),
    ae_all_iff.mpr fun a => ae_all_iff.mpr (ha a)] with ω hs h ht hf hg hn hn' hne he he'
  have had : AnalyticAt ℝ d (sample k ω) := hg.sub hf
  intro hzero
  obtain ⟨a,b,hp,h₁,h₂⟩ := two_silent hd had (h had hzero) hv
  rcases ht a b hp (hs k) hf hg hn hn' hne he he' with h'|h'
  · exact (one_rank (hs k) had).mp h' (Filter.Eventually.self_of_nhds h₁)
  exact (one_rank (hs k) had).mp h' (Filter.Eventually.self_of_nhds h₂)

open private extend_strict from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion

/-- Information unchanged when one coupling combination is hidden. -/
def Blind (v : X n) (N : Set (X n × ℝ)) : Prop :=
  ∀ x r, (x,r)∈N → ∀ t : ℝ, (x+t • v,r)∈N

private theorem misses {f : Profile k} {v : X (k+1)}
    {N : Set (X (k+1) × ℝ)} (hn : volume N=0) (hb : Blind v N) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ f x → Sensitive x f v → (x,f x) ∉ N := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (X (k+1) × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun p : X (k+1) × ℝ => (p.1+B p.2,f p.1)
  let U := {p : X (k+1) × ℝ | AnalyticAt ℝ f p.1 ∧ Sensitive p.1 f v}
  have h : volume (F ⁻¹' N ∩ U)=0 := by
    apply PathMonodromy.regular_null _ hn
    rintro ⟨x,t⟩ ⟨ha,hv⟩
    have hi : Function.Injective ((fderiv ℝ f x).comp B) := by
      intro a b he
      change fderiv ℝ f x (a • v)=fderiv ℝ f x (b • v) at he
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
      exact mul_right_cancel₀ hv he
    exact extend_strict ha.hasStrictFDerivAt hi t
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp h)]
    with x hx ha hv he
  obtain ⟨t,ht⟩ := hx.exists
  exact ht ⟨hb x _ he t,ha,hv⟩

abbrev delay (k s : ℕ) := crossingWait (k+1) (nearHilbertContinuousCircuitBudget (k+3)) s

def Dates (k : ℕ) (P : Profile k → Prop) :=
  P (initial (k+1)) ∧ ∀ s ≤ nearHilbertContinuousCircuitBudget (k+3),
    P (absolute (k+1) s) ∧ P (delay k s)

private theorem Dates.mono {P Q : Profile k → Prop} (hp : Dates k P)
    (h : ∀ f, P f → Q f) : Dates k Q :=
  ⟨h _ hp.1,fun s hs => ⟨h _ (hp.2 s hs).1,h _ (hp.2 s hs).2⟩⟩

private def Input (p : X (k+1)) :=
  (AnalyticAt ℝ (initial (k+1)) p ∧ initial (k+1) p≠0 ∧ Equation p (initial (k+1) p)) ∧
    ∀ s ≤ nearHilbertContinuousCircuitBudget (k+3),
      AnalyticAt ℝ (absolute (k+1) s) p ∧ absolute (k+1) s p≠0 ∧
      delay k s p≠0 ∧ Equation p (absolute (k+1) s p)

private theorem inputs : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, Input (sample k ω) := by
  filter_upwards [gaussian_stable_dates,contact_equations] with ω hw he
  filter_upwards [hw,he] with k h he
  obtain ⟨hp,ha,hv⟩ := h
  refine ⟨⟨ha,hp.ne',he.1⟩,?_⟩
  intro s hs
  obtain ⟨h₀,h₁,_⟩ := hv s hs
  have h' : initial (k+1) (sample k ω)<absolute (k+1) s (sample k ω) := sub_pos.mp h₀
  exact ⟨h₁,(hp.trans h').ne',h₀.ne',he.2 s hs⟩

private theorem all_sensitive (v : X (k+1)) {N : Set (X (k+1) × ℝ)}
    (hn : volume N=0) (hb : Blind v N) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, v≠0 → Input (sample k ω) →
      Dates k (fun f => Sensitive (sample k ω) f v ∧ (sample k ω,f (sample k ω))∉N) := by
  by_cases hv : v≠0
  · have ha (f : Profile k) := (prefix_density k).ae (misses (f:=f) hn hb)
    filter_upwards [sees_date (invariant_crossing (k+1)) hv,
      ae_all_iff.mpr (fun s => sees_date (invariant_visit (k+1) s) hv),
      ae_all_iff.mpr (fun s => sees_wait (invariant_crossing _) (invariant_visit (k+1) s) hv),
      ha (initial (k+1)),ae_all_iff.mpr (fun s => ha (absolute (k+1) s)),
      ae_all_iff.mpr (fun s => ha (delay k s))] with ω h₁ h₂ h₃ u₁ u₂ u₃ _ h
    obtain ⟨⟨hf,hf₀,hfe⟩,h⟩ := h
    have hy := h₁ hf hf₀ hfe
    refine ⟨⟨hy,u₁ hf hy⟩,?_⟩
    intro s hs
    obtain ⟨hg,hg₀,hd,hge⟩ := h s hs
    have hz := h₂ s hg hg₀ hge
    have hw := h₃ s hf hg hf₀ hg₀ hd hfe hge
    exact ⟨⟨hz,u₂ s hg hz⟩,⟨hw,u₃ s (hg.sub hf) hw⟩⟩
  exact .of_forall fun _ h => (hv h).elim

/-- A countable catalogue may specify a different hidden direction and
a different conditional null test at each entry. All budgets share the draw. -/
theorem gaussian_omission {ι : ℕ → Type} [∀ k, Countable (ι k)]
    (v : ∀ k, ι k → X (k+1)) {N : ∀ k, ι k → Set (X (k+1) × ℝ)}
    (hn : ∀ k i, volume (N k i)=0) (hb : ∀ k i, Blind (v k i) (N k i)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ i, v k i≠0 →
      Dates k (fun f => Sensitive (sample k ω) f (v k i) ∧
        (sample k ω,f (sample k ω))∉N k i) := by
  filter_upwards [inputs,ae_all_iff.mpr fun k => ae_all_iff.mpr fun i =>
    all_sensitive (v k i) (hn k i) (hb k i)] with ω h ha
  filter_upwards [h] with k hk i hi using ha k i hi hk

theorem gaussian_forecasts {ι : ℕ → Type} [∀ k, Countable (ι k)]
    (v : ∀ k, ι k → X (k+1)) {F : ∀ k, ι k → Profile k}
    (hm : ∀ k i, Measurable (F k i))
    (hb : ∀ k i x (t : ℝ), F k i (x+t • v k i)=F k i x) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ i, v k i≠0 →
      Dates k (fun f => f (sample k ω)≠F k i (sample k ω)) := by
  let N (k) (i : ι k) := {p : X (k+1) × ℝ | p.2=F k i p.1}
  have hz (k) (i : ι k) : volume (N k i)=0 := by
    have h : MeasurableSet (N k i) :=
      measurableSet_eq_fun measurable_snd ((hm k i).comp measurable_fst)
    rw [Measure.volume_eq_prod,Measure.measure_prod_null h]
    apply Eventually.of_forall
    intro x
    change volume {r | r=F k i x}=0
    exact measure_singleton _
  have hg (k) (i : ι k) : Blind (v k i) (N k i) := by
    intro x r hr t
    exact (show r=F k i x from hr).trans (hb k i x t).symm
  filter_upwards [gaussian_omission v hz hg] with ω h
  filter_upwards [h] with k hk i hi using (hk i hi).mono fun _ h => h.2

/-- The gradient components on all 12K−9 fields have no nonzero
linear relation over any fixed countable subfield. -/
theorem gaussian_gradients (F : Subfield ℝ) [Countable F] :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ c : SingleDirection.Index (k+1) → F, c≠0 →
      Dates k (fun f => fderiv ℝ f (sample k ω) (fun i => (c i:ℝ))≠0) := by
  let v (k) (c : SingleDirection.Index (k+1) → F) := fun i => (c i:ℝ)
  let N (k) (_ : SingleDirection.Index (k+1) → F) := (∅ : Set (X (k+1) × ℝ))
  have hn (k) (c) : volume (N k c)=0 := measure_empty
  have hb (k) (c) : Blind (v k c) (N k c) := fun _ _ h => h.elim
  filter_upwards [gaussian_omission v hn hb] with ω h
  filter_upwards [h] with k hk c hc
  have hv : v k c≠0 := by
    intro he
    exact hc (funext fun i => Subtype.ext (congrFun he i))
  exact (hk c hv).mono fun _ h => h.1

#print axioms axes_rank
#print axioms gaussian_omission
#print axioms gaussian_forecasts
#print axioms gaussian_gradients
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
