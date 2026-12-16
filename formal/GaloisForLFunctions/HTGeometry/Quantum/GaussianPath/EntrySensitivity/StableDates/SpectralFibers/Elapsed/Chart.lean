import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Elapsed.Rank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Physical
import GaloisForLFunctions.HTGeometry.FiniteUnitaryDeterminantExponential
import GaloisForLFunctions.HTGeometry.Quantum.LinearResponse.PauliAbelRecovery

/-! # Selecting a two-dimensional tangent plane

After fixing r readings by adjusting r coefficients, every other
coupling direction has a corrected tangent. A single combination
of two tangents tests countably many differentials at once. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open MeasureTheory Set Filter Topology
open private pack_zero from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
variable {n r : ℕ} {p : Fields n} {h : Fields n → Fields r}
variable {M : Fields r →L[ℝ] Fields n} {v w : Fields n} {f : Fields n → ℝ}

/-- Put a fresh direction before the adjustable coordinates. -/
def augment (M : Fields r →L[ℝ] Fields n) (v : Fields n) :
    Fields (r+1) →L[ℝ] Fields n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => y 0 • v + M (fun i => y i.succ)
    map_add' := by
      intro y z
      change (y 0+z 0) • v + M ((fun i : Fin r => y i.succ)+(fun i => z i.succ))=_
      rw [add_smul,map_add]
      abel
    map_smul' := by
      intro t y
      change (t * y 0) • v + M (t • (fun i : Fin r => y i.succ))=t • _
      rw [map_smul,smul_add,mul_smul] }

theorem augment_apply (M : Fields r →L[ℝ] Fields n) (v : Fields n) (y : Fields (r+1)) :
    augment M v y=y 0 • v + M (fun i => y i.succ) := rfl

theorem augment_cons (M : Fields r →L[ℝ] Fields n) (v : Fields n) (t : ℝ) (y : Fields r) :
    augment M v (Fin.cons t y)=t • v+M y := by
  simp only [augment_apply,Fin.cons_zero,Fin.cons_succ]

theorem adjust (hr : Regular M h p) (v : Fields n) :
    ∃ a : Fields r, fderiv ℝ h p (v-M a)=0 := by
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective
    (f:=((fderiv ℝ h p).comp M).toLinearMap) hr (fderiv ℝ h p v)
  change fderiv ℝ h p (M a)=_ at ha
  exact ⟨a,by rw [map_sub,ha,sub_self]⟩

/-- A square minor is equivalent to motion along the corrected tangent. -/
theorem adjusted {a : Fields r} (hh : AnalyticAt ℝ h p) (hr : Regular M h p)
    (hf : AnalyticAt ℝ f p) (ha : fderiv ℝ h p (v-M a)=0) :
    Regular (augment M v) (pack f h) p ↔ fderiv ℝ f p (v-M a) ≠ 0 := by
  rw [Regular,injective_iff_map_eq_zero]
  simp only [ContinuousLinearMap.comp_apply,pack_deriv hf hh,pack_zero,and_imp]
  constructor
  · intro hi he
    have hz : augment M v (Fin.cons 1 (-a))=v-M a := by
      rw [augment_cons,one_smul,map_neg,sub_eq_add_neg]
    have hx := hi (Fin.cons 1 (-a)) (hz.symm ▸ he) (hz.symm ▸ ha)
    exact one_ne_zero (pack_zero _ _ |>.mp hx).1
  intro hn y hy hy'
  let b : Fields r := fun i => y i.succ
  have hb : b + y 0 • a=0 := by
    apply hr
    change fderiv ℝ h p (M (b+y 0 • a))=fderiv ℝ h p (M 0)
    have he : M (b+y 0 • a)=augment M v y-y 0 • (v-M a) := by
      rw [map_add,map_smul,augment_apply,smul_sub]
      unfold b
      abel
    rw [he,map_sub,hy',map_smul,ha,smul_zero,sub_zero,map_zero,map_zero]
  have he : augment M v y=y 0 • (v-M a) := by
    have h₁ : b= -(y 0 • a) := eq_neg_of_add_eq_zero_left hb
    change y 0 • v+M b=_
    rw [h₁,map_neg,map_smul,smul_sub,sub_eq_add_neg]
  rw [he,map_smul,smul_eq_mul] at hy
  have hy₀ := (mul_eq_zero.mp hy).resolve_right hn
  rw [hy₀,zero_smul,add_zero] at hb
  funext i
  cases i using Fin.cases with
  | zero => exact hy₀
  | succ i => exact congrFun hb i

private theorem adjusted_combo {a b : Fields r} (hh : AnalyticAt ℝ h p)
    (hr : Regular M h p) (hf : AnalyticAt ℝ f p)
    (ha : fderiv ℝ h p (v-M a)=0) (hb : fderiv ℝ h p (w-M b)=0) (t : ℝ) :
    Regular (augment M (v+t • w)) (pack f h) p ↔
      fderiv ℝ f p (v-M a)+t*fderiv ℝ f p (w-M b) ≠ 0 := by
  have he : v+t • w - M (a+t • b) = (v-M a)+t • (w-M b) := by
    rw [map_add,map_smul,smul_sub]
    abel
  have hh' : fderiv ℝ h p (v+t • w-M (a+t • b))=0 := by
    rw [he,map_add,map_smul,ha,hb,smul_zero,zero_add]
  rw [adjusted hh hr hf hh',he,map_add,map_smul,smul_eq_mul]

theorem combo_fails (hh : AnalyticAt ℝ h p) (hr : Regular M h p) (hf : AnalyticAt ℝ f p)
    (hv : ¬Regular (augment M v) (pack f h) p)
    (hw : ¬Regular (augment M w) (pack f h) p) (t : ℝ) :
    ¬Regular (augment M (v+t • w)) (pack f h) p := by
  obtain ⟨a,ha⟩ := adjust hr v
  obtain ⟨b,hb⟩ := adjust hr w
  rw [adjusted hh hr hf ha,not_not] at hv
  rw [adjusted hh hr hf hb,not_not] at hw
  rw [adjusted_combo hh hr hf ha hb,hw,hv,mul_zero,zero_add,not_not]

def Seen (M : Fields r →L[ℝ] Fields n) (v w : Fields n) (h : Fields n → Fields r)
    (p : Fields n) (f : Fields n → ℝ) :=
  Regular (augment M v) (pack f h) p ∨ Regular (augment M w) (pack f h) p

theorem generic_combo {ι : Type} [Countable ι] (hh : AnalyticAt ℝ h p) (hr : Regular M h p)
    (v w : Fields n) (g : ι → Fields n → ℝ) :
    ∃ t : ℝ, ∀ i, AnalyticAt ℝ (g i) p → Seen M v w h p (g i) →
      Regular (augment M (v+t • w)) (pack (g i) h) p := by
  obtain ⟨a,ha⟩ := adjust hr v
  obtain ⟨b,hb⟩ := adjust hr w
  have ok (i : ι) : ∀ᵐ t : ℝ ∂volume, AnalyticAt ℝ (g i) p → Seen M v w h p (g i) →
      Regular (augment M (v+t • w)) (pack (g i) h) p := by
    by_cases hi : AnalyticAt ℝ (g i) p ∧ Seen M v w h p (g i)
    · let A := fderiv ℝ (g i) p (v-M a)
      let B := fderiv ℝ (g i) p (w-M b)
      have hne : A ≠ 0 ∨ B ≠ 0 :=
        hi.2.imp (adjusted hh hr hi.1 ha).mp (adjusted hh hr hi.1 hb).mp
      have hs : {t : ℝ | A+t*B=0}.Subsingleton := by
        intro x hx y hy
        change A+x*B=0 at hx
        change A+y*B=0 at hy
        have hB : B ≠ 0 := by
          intro he
          rw [he,mul_zero,add_zero] at hx
          exact (hne.resolve_left (not_not.mpr hx)) he
        exact mul_right_cancel₀ hB (add_left_cancel (hx.trans hy.symm))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hs.countable.measure_zero volume)]
        with t ht _ _
      exact (adjusted_combo hh hr hi.1 ha hb t).mpr ht
    exact .of_forall fun _ h₁ h₂ => (hi ⟨h₁,h₂⟩).elim
  exact (ae_all_iff.mpr ok).exists

#print axioms adjusted
#print axioms generic_combo

private theorem action_rule {g : Fields n → ℝ} (hf : AnalyticAt ℝ f p)
    (hg : AnalyticAt ℝ g p) (z : Fields n) :
    fderiv ℝ (fun x => f x*g x) p z =
      f p * fderiv ℝ g p z + fderiv ℝ f p z * g p := by
  have ht := line_deriv p z
  have h₀ : p = line p z 0 := by simp [line]
  have h₁ := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht h₀
  have h₂ := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht h₀
  have h₃ := (hf.mul hg).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht h₀
  have he := h₃.unique (h₁.mul h₂)
  simp only [Function.comp_apply,←h₀] at he
  exact he.trans (add_comm ..)

/-- On the two-dimensional fiber, independent charges cannot both
be pinned by the respective clocks when the lag has zero differential. -/
theorem seen_action {g A B : Fields n → ℝ}
    (hh : AnalyticAt ℝ h p) (hr : Regular M h p)
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hA : AnalyticAt ℝ A p) (hB : AnalyticAt ℝ B p)
    (hf' : f p ≠ 0) (hg' : g p ≠ 0)
    (h₀ : Regular (augment M v) (pack A h) p)
    (h₂ : Regular (augment (augment M w) v) (pack A (pack B h)) p)
    (hl : ¬Seen M v w h p (fun x => g x-f x)) :
    Seen M v w h p (fun x => f x*A x) ∨ Seen M v w h p (fun x => g x*B x) := by
  obtain ⟨a,ha⟩ := adjust hr v
  obtain ⟨b,hb⟩ := adjust hr w
  let V := v-M a
  let W := w-M b
  let c := fderiv ℝ A p V
  let d := fderiv ℝ A p W
  have hc : c ≠ 0 := (adjusted hh hr hA ha).mp h₀
  let Z := d • V - c • W
  have still (F : Fields n → ℝ) (hF : AnalyticAt ℝ F p) (hn : ¬Seen M v w h p F) :
      fderiv ℝ F p V=0 ∧ fderiv ℝ F p Z=0 := by
    have hx : fderiv ℝ F p V=0 :=
      not_ne_iff.mp (fun he => hn (.inl ((adjusted hh hr hF ha).mpr he)))
    have hy : fderiv ℝ F p W=0 :=
      not_ne_iff.mp (fun he => hn (.inr ((adjusted hh hr hF hb).mpr he)))
    exact ⟨hx,by rw [show Z=d • V - c • W from rfl,map_sub,map_smul,map_smul,hx,hy,
      smul_zero,smul_zero,sub_zero]⟩
  by_contra! hn
  obtain ⟨hn₁,hn₂⟩ := hn
  obtain ⟨hu,hv⟩ := still _ (hf.mul hA) hn₁
  rw [action_rule hf hA] at hu hv
  have hnA : A p≠0 := by
    intro he
    rw [he,mul_zero,add_zero] at hu
    exact mul_ne_zero hf' hc hu
  have hZA : fderiv ℝ A p Z=0 := by
    unfold Z
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm d c)
  rw [hZA,mul_zero,zero_add] at hv
  have hz : fderiv ℝ f p Z=0 := (mul_eq_zero.mp hv).resolve_right hnA
  have hzg := (still _ (hg.sub hf) hl).2
  rw [fderiv_fun_sub hg.differentiableAt hf.differentiableAt,ContinuousLinearMap.sub_apply,hz,sub_zero]
    at hzg
  have hzB := (still _ (hg.mul hB) hn₂).2
  rw [action_rule hg hB,hzg,zero_mul,add_zero] at hzB
  have hZh : fderiv ℝ h p Z=0 := by
    unfold Z V W
    rw [map_sub,map_smul,map_smul,ha,hb,smul_zero,smul_zero,sub_zero]
  let y : Fields (r+2) := Fin.cons d (Fin.cons (-c) (c • b - d • a))
  have hy : augment (augment M w) v y=Z := by
    unfold y Z V W
    rw [augment_cons,augment_cons,map_sub,map_smul,map_smul,neg_smul,smul_sub,smul_sub]
    abel
  have hy' : y=0 := by
    apply (injective_iff_map_eq_zero _).mp h₂
    rw [ContinuousLinearMap.comp_apply,hy,pack_deriv hA (analytic_pack hB hh),pack_zero,
      pack_deriv hB hh,pack_zero]
    exact ⟨hZA,(mul_eq_zero.mp hzB).resolve_left hg',hZh⟩
  exact hc (neg_eq_zero.mp (pack_zero _ _ |>.mp ((pack_zero _ _ |>.mp hy').2)).1)

#print axioms seen_action
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed

/-! ## Independence of the two charges pinned on a fiber

A linear relation between the charges, modulo the known readings,
would confine one varying charge to the roots of a fixed quadratic. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Filter Topology Finset
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
open SpectralJets.IsospectralFrames
open private trace_chainPauliEnsemble_zero from GaloisForLFunctions.HTGeometry.Quantum.LinearResponse.PauliAbelRecovery
open private pack_row from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Physical
variable {r k : ℕ}

private theorem quadratic {A : ℝ → ℝ} {a b c : ℝ} (h : deriv A 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), a*(A t*A t)+b*A t=c) : a=0 := by
  have hA := (differentiableAt_of_deriv_ne_zero h).hasDerivAt
  have h₁ := ((hA.fun_mul hA).const_mul a).add (hA.const_mul b)
  have hd := h₁.unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq he)
  have hz : 2*a*A 0+b=0 := (mul_eq_zero.mp
    (show (2*a*A 0+b)*deriv A 0=0 by linear_combination hd)).resolve_right h
  by_contra hn
  have hal : A =ᶠ[𝓝 0] fun _ => A 0 := by
    filter_upwards [he] with t ht
    have hq : a*((A t-A 0)^2)=0 := by
      linear_combination ht - he.self_of_nhds - (A t-A 0)*hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left hn))
  exact h (hal.deriv_eq.trans (deriv_const ..))

private theorem first_zero {A B f g : ℝ → ℝ} {c d e u v δ : ℝ}
    (hd : δ ≠ 0) (hA : deriv A 0 ≠ 0)
    (ht : ∀ᶠ t in 𝓝 0, g t-f t=δ)
    (ha : ∀ᶠ t in 𝓝 0, f t*A t=c)
    (hb : ∀ᶠ t in 𝓝 0, g t*B t=d)
    (hp : ∀ᶠ t in 𝓝 0, u*A t+v*B t=e) : u=0 := by
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), (u*δ)*(A t*A t)+(u*c+v*d-e*δ)*A t=e*c := by
    filter_upwards [ht,ha,hb,hp] with t ht ha hb hp
    linear_combination g t*A t*hp - v*A t*hb + (e-u*A t)*ha + (e-u*A t)*A t*ht
  exact (mul_eq_zero.mp (quadratic hA hq)).resolve_right hd

private theorem trace_free (x : Couplings k) : ∑ i, levels (k+3) x i=0 := by
  let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian (k+3)) x
  have h : ∑ i, sortedTuple H.eigenvalues i=∑ i, H.eigenvalues i :=
    Equiv.sum_comp (Tuple.sort H.eigenvalues) H.eigenvalues
  refine h.trans (Complex.ofReal_eq_zero.mp ?_)
  rw [Complex.ofReal_sum,←isHermitian_trace_eq_sum_eigenvalues H]
  exact trace_chainPauliEnsemble_zero _ _

private theorem combine_zero {c : ListOf k r} {u : Fields r}
    (hc : ∀ a b, combine c u a=combine c u b) (x : Couplings k) :
    ∑ i, u i * observe c x i=0 := by
  calc
    _ = ∑ j, levels (k+3) x j * combine c u j := by
      simp only [observe,readings,combine,mul_sum,levels]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j, levels (k+3) x j * combine c u 0 :=
      sum_congr rfl fun j _ => by rw [hc j 0]
    _ = 0 := by rw [←sum_mul,trace_free,zero_mul]

def prepend (m : Levels k → ℤ) (c : ListOf k r) : ListOf k (r+1) :=
  Fin.cons (fun j => (m j:ℝ)) c

theorem observe_prepend (m : Levels k → ℤ) (c : ListOf k r) :
    observe (prepend m c)=pack (rowValue m) (observe c) := (pack_row m c).symm

private theorem remove_head {m : Levels k → ℤ} {c : ListOf k r}
    (hi : independentModConstants c) (u : Fields (r+1)) (hu : u 0=0)
    (he : ∀ a b, combine (prepend m c) u a=combine (prepend m c) u b) :
    u=0 := by
  have htail : (fun i : Fin r => u i.succ)=0 := by
    apply hi
    intro a b
    simpa only [combine,Fin.sum_univ_succ,prepend,Fin.cons_zero,Fin.cons_succ,
      hu,zero_mul,zero_add] using he a b
  funext i
  cases i using Fin.cases with
  | zero => exact hu
  | succ i => exact congrFun htail i

/-- A nonzero delay together with both pinned products forces
independence even after adjoining every fixed reading. -/
theorem independent_pins {X : ℝ → Couplings k} {a b : ℝ → ℝ}
    {m n : Levels k → ℤ} {c : ListOf k r} {δ : ℝ}
    (hd : δ≠0) (ht : ∀ᶠ t in 𝓝 0, b t-a t=δ)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), observe c (X t)=observe c (X 0))
    (hi : independentModConstants (prepend n c))
    (hm : deriv (fun t => rowValue m (X t)) 0 ≠ 0) {D E : ℝ}
    (ha : ∀ᶠ t in 𝓝 0, a t * rowValue m (X t)=D)
    (hb : ∀ᶠ t in 𝓝 0, b t * rowValue n (X t)=E) :
    independentModConstants (prepend m (prepend n c)) := by
  intro u he
  apply remove_head hi u _ he
  let v (i : Fin (r+1)) := u i.succ
  let e := ∑ j : Fin r, v j.succ * observe c (X 0) j
  refine first_zero (v:=v 0) (e:= -e) hd hm ht ha hb ?_
  filter_upwards [hx] with t ht
  have hh := combine_zero he (X t)
  rw [observe_prepend,Fin.sum_univ_succ] at hh
  simp only [pack,Fin.cons_zero,Fin.cons_succ] at hh
  change u 0 * rowValue m (X t)+(∑ i, v i * observe (prepend n c) (X t) i)=0 at hh
  rw [observe_prepend,Fin.sum_univ_succ] at hh
  simp only [pack,Fin.cons_zero,Fin.cons_succ,ht] at hh
  exact eq_neg_of_add_eq_zero_left ((add_assoc ..).trans hh)

#print axioms independent_pins
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed

/-! ## Conditional rank of an elapsed circuit wait

An inverse spectral chart keeps the readings fixed and varies one
extra charge. At a regular nearby point every nonzero charge varies
on that curve. The two pinned actions then contradict the choice
of direction. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Set Filter MeasureTheory Topology Metric
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
open SpectralJets.IsospectralFrames
open private minor analytic_minor fixed_date inverse_map from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
open private some_charge from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Packets
variable {n r k : ℕ}

/-- Countably many analytic minors nonzero at the base remain
simultaneously nonzero almost everywhere in a common ball. -/
private theorem select_chart {ι : Type} [Countable ι]
    (B : Fields r →L[ℝ] Fields n) (Y : ι → Fields n → Fields r)
    {x : Fields r} {W : Fields r → Fields n} (hW : AnalyticAt ℝ W x)
    {L Q : Fields r → Prop} (hL : ∀ᶠ y in 𝓝 x, L y)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (Y i) (W y))
    (hQ : ∀ᵐ y ∂volume, Q y) :
    ∃ w, (∀ᶠ y in 𝓝 w, L y) ∧ Q w ∧ ∀ i, Regular B (Y i) (W x) → Regular B (Y i) (W w) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp (hL.and (ha.and hW.eventually_analyticAt))
  let F (i : ι) := minor B (Y i) ∘ W
  have hf (i) : AnalyticOnNhd ℝ (F i) (ball x s) := by
    intro y hy
    exact (analytic_minor B _ ((h hy).2.1 i)).comp (h hy).2.2
  have hag := hQ.and (ae_all_iff.mpr fun i => ae_germ (F i))
  obtain ⟨w,hw,hq,hw₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hs)) (ae_restrict_of_ae hag)
  refine ⟨w,Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (fun _ hy => (h hy).1),hq,?_⟩
  intro i hi
  apply (regular_iff B _ _).mpr
  intro hz
  have he : F i =ᶠ[𝓝 w] fun _ => (0:ℝ) := hw₀ i (hf i w hw) hz
  have he₀ := (hf i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball x s).isPreconnected hw he (Metric.mem_ball_self hs)
  exact (regular_iff B _ _).mp hi he₀

abbrev Charges (k : ℕ) := Levels k → ℤ
abbrev Index (k : ℕ) := Option Bool × Charges k

def action (f : Couplings k → ℝ) (m : Charges k) (x : Couplings k) := f x * rowValue m x

def test (f g : Couplings k → ℝ) (i : Index k) :=
  match i.1 with
  | none => rowValue i.2
  | some false => action f i.2
  | some true => action g i.2

abbrev Simple (p : Couplings k) := p ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3))

theorem analytic_test {p : Couplings k} {f g : Couplings k → ℝ}
    (hs : Simple p) (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (i : Index k) :
    AnalyticAt ℝ (test f g i) p := by
  obtain ⟨a,m⟩ := i
  cases a with
  | none => exact row_analytic m hs
  | some b =>
    cases b with
    | false => exact hf.mul (row_analytic m hs)
    | true => exact hg.mul (row_analytic m hs)

def Charge (m : Charges k) := m≠0 ∧ (∑ i, m i)=0

def Distinguishes (B : Plane k r) (c : ListOf k r) (f g : Couplings k → ℝ) (p : Couplings k) :=
  ∀ m n : Charges k, Charge m → Charge n → independentModConstants (prepend m (prepend n c)) →
    Regular B (pack (action f m) (observe c)) p ∨ Regular B (pack (action g n) (observe c)) p

variable {p : Couplings k} {B : Plane k r} {c : ListOf k r}
variable {f g : Couplings k → ℝ} {l j : Levels k} {q : Test l} {s : Test j}

private theorem gap_arc {X : ℝ → Couplings k} (ha : ∀ m : Charges k, Arc (rowValue m ∘ X))
    (l : Levels k) (i : Other l) : Arc (gap X l i) := by
  have he : gap X l i=rowValue (extendRow l (Pi.single i 1)) ∘ X := by
    funext t
    simp only [Function.comp_apply,rowValue,extendRow_value]
    simp [Pi.single_apply,gap,levels]
  rw [he]
  exact ha _

private theorem decoded {a : ℝ → ℝ} {X : ℝ → Couplings k} (hp : Pinned q X a) :
    ∃ m : Charges k, Charge m ∧ ∃ r : ℝ, ∀ᶠ t in 𝓝 0, a t * rowValue m (X t)=r := by
  obtain ⟨i,j,he,r,hr⟩ := hp
  refine ⟨charge l i.val-charge l j.val,⟨sub_ne_zero.mpr ((charge_injective l).ne
    (Subtype.val_injective.ne he)),?_⟩,r,?_⟩
  · rw [Finset.sum_sub_distrib]
    simp only [charge,extendRow_sum,sub_self]
  rw [←row_diff]
  exact hr

private theorem on_curve {w : Fields (r+1)} {m : Charges k}
    {V : Fields (r+1) → Fields (r+1)}
    (hc : FreeOfCharges c) (hm : Charge m)
    (hchart : ∀ᶠ y in 𝓝 w, pack (rowValue m) (observe c) (p+B (V y))=y)
    (hV : AnalyticAt ℝ V w) (hs : Simple (p+B (V w)))
    (hf : AnalyticAt ℝ f (p+B (V w))) (hg : AnalyticAt ℝ g (p+B (V w)))
    (hd : Detects B (p+B (V w)) c) (ht : Distinguishes B c f g (p+B (V w)))
    (hδ : g (p+B (V w))-f (p+B (V w))≠0)
    (hfix : ∀ᶠ t in 𝓝 (0:ℝ), let y := p+B (V (line w (direction r) t))
      g y-f y=g (p+B (V w))-f (p+B (V w)))
    (hq : ∀ᶠ y in 𝓝 w, Contact (amp q) (rate q) f (p+B (V y)))
    (hs' : ∀ᶠ y in 𝓝 w, Contact (amp s) (rate s) g (p+B (V y)))
    (h₁ : ∃ i, amp q i (p+B (V w))≠0) (h₂ : ∃ i, amp s i (p+B (V w))≠0)
    (har : ∀ a : Charges k, Along (fun y => rowValue a (p+B (V y))) w (direction r))
    (hap : ∀ z : Parameters (Fintype.card (ChainLabel (k+3))),
      Along (fun y => parameterEval (p+B (V y)) z) w (direction r)) : False := by
  let R := line w (direction r)
  let X (t) := p+B (V (R t))
  have h0 : R 0=w := by simp [R,line]
  have hx : X 0=p+B (V w) := by unfold X; rw [h0]
  have hr : AnalyticAt ℝ R 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hlim : Tendsto R (𝓝 0) (𝓝 w) := h0 ▸ hr.continuousAt.tendsto
  have hx' : AnalyticAt ℝ (f ∘ X) 0 :=
    hf.comp_of_eq (analyticAt_const.add ((B.analyticAt _).comp (hV.comp_of_eq hr h0))) hx
  have hvc := analytic_observe c hs
  have hvm := row_analytic m hs
  have hv := hd m hm.1 hm.2
  have sep : Separates X := fun a ha ha' =>
    (inverse_axis hV hvm hvc (row_analytic a hs) hv hchart).mp (hd a ha ha')
  have hX : ∀ᶠ t in 𝓝 (0:ℝ), observe c (X t)=observe c (X 0) := by
    filter_upwards [hlim.eventually hchart] with t hh
    funext i
    rw [hx]
    have he := congrFun hh i.succ
    have he' := congrFun hchart.self_of_nhds i.succ
    simp only [pack,Fin.cons_succ,R,line,Pi.add_apply,Pi.smul_apply,direction,
      Pi.single_eq_of_ne (Fin.succ_ne_zero i),smul_zero,add_zero] at he he'
    exact he.trans he'.symm
  rw [←hx] at h₁ h₂
  have ha : ∀ a : Charges k, Arc (rowValue a ∘ X) := har
  obtain ⟨hp,hp'⟩ := pins q s X (f ∘ X) (g ∘ X) hx' hδ hfix sep
    (gap_arc ha _) (gap_arc ha _) (fun i => hap _) (fun i => ha _) (fun i => hap _) (fun i => ha _)
    h₁ h₂ (hlim.eventually hq) (hlim.eventually hs')
  obtain ⟨A,hA,D,hD⟩ := decoded hp
  obtain ⟨C,hC,E,hE⟩ := decoded hp'
  have hi := independent_pins hδ hfix hX (hc C hC.1 hC.2) (sep _ hA.1 hA.2) hD hE
  rcases ht A C hA hC hi with h|h
  · have hact : AnalyticAt ℝ (action f A) (p+B (V w)) := hf.mul (row_analytic _ hs)
    apply (inverse_axis hV hvm hvc hact hv hchart).mp h
    have he : (fun t => action f A (X t)) =ᶠ[𝓝 0] fun _ => D := hD
    exact he.deriv_eq.trans (deriv_const ..)
  have hact : AnalyticAt ℝ (action g C) (p+B (V w)) := hg.mul (row_analytic _ hs)
  apply (inverse_axis hV hvm hvc hact hv hchart).mp h
  have he : (fun t => action g C (X t)) =ᶠ[𝓝 0] fun _ => E := hE
  exact he.deriv_eq.trans (deriv_const ..)

/-- The chosen face of the hidden plane has an invertible date
minor arbitrarily nearby. It carries both original contact equations. -/
theorem rank_near (hc : FreeOfCharges c) (hs : Simple p)
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (hδ : g p-f p≠0)
    (hd : Detects B p c) (ht : Distinguishes B c f g p)
    (h₁ : ∃ i, amp q i p≠0) (h₂ : ∃ i, amp s i p≠0)
    (hq : ∀ᶠ y in 𝓝 p, Contact (amp q) (rate q) f y)
    (hs' : ∀ᶠ y in 𝓝 p, Contact (amp s) (rate s) g y) :
    ∃ᶠ x in 𝓝 p, Regular B (pack (fun y => g y-f y) (observe c)) x := by
  intro bad
  obtain ⟨m,hm,hm'⟩ := some_charge k
  obtain ⟨F,hF,hrow,hobs,hpoly⟩ := algebraic_plane p B c
  letI : Countable F := hF
  letI : Countable (Parameters (Fintype.card (ChainLabel (k+3)))) :=
    AddMonoidAlgebra.coeff_injective.countable
  let Y := pack (rowValue m) (observe c)
  let R := fun i : Index k => pack (test f g i) (observe c)
  let a (x) := g x-f x
  have hu := row_analytic m hs
  have hh := analytic_observe c hs
  have hr := hd m hm hm'
  obtain ⟨V,hV,h0,hVY⟩ := inverse_map (analytic_pack hu hh) hr
  let W (q) := p+B (V q)
  have hw : AnalyticAt ℝ W (Y p) := analyticAt_const.add ((B.analyticAt _).comp hV)
  have hwp : W (Y p)=p := by simp only [W,Y,h0,map_zero,add_zero]
  have hlim := hw.continuousAt.tendsto
  rw [hwp] at hlim
  have hsim : ∀ᶠ z in 𝓝 (Y p), Simple (W z) :=
    hlim.eventually ((isOpen_simpleEnsembleLocus _).mem_nhds hs)
  have hfg := hlim.eventually (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have htest : ∀ᶠ z in 𝓝 (Y p), ∀ i, AnalyticAt ℝ (R i) (W z) := by
    filter_upwards [hsim,hfg] with z hz hf' i
    exact analytic_pack (analytic_test hz hf'.1 hf'.2 i) (analytic_observe _ hz)
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨i',hi'⟩ := h₂
  have h₁' : AnalyticAt ℝ (amp q i) p := analytic_parameterEval _ _
  have h₂' : AnalyticAt ℝ (amp s i') p := analytic_parameterEval _ _
  have hkeep := hlim.eventually (((hg.sub hf).continuousAt.eventually_ne hδ).and
    ((h₁'.continuousAt.eventually_ne hi).and (h₂'.continuousAt.eventually_ne hi')))
  have hpass := hlim.eventually ((regular_near B Y (analytic_pack hu hh) hr).and bad)
  have hnear := hV.eventually_analyticAt.and
    (hsim.and (hfg.and (hVY.and (hpass.and (hkeep.and (hlim.eventually (hq.and hs')))))))
  have hall := (ae_all_iff.mpr fun u : Charges k => ae_restricted F (rowValue u ∘ W)).and
    (ae_all_iff.mpr fun z : Parameters (Fintype.card (ChainLabel (k+3))) =>
      ae_restricted F (fun x => parameterEval (W x) z))
  obtain ⟨w,hw',⟨har,hap⟩,hreg⟩ := select_chart B R hw hnear htest hall
  rw [hwp] at hreg
  obtain ⟨hwV,hws,⟨hwf,hwg⟩,hwe,_,⟨hwd,hwi,hwi'⟩,_⟩ := hw'.self_of_nhds
  have hwW : AnalyticAt ℝ W w := analyticAt_const.add ((B.analyticAt _).comp hwV)
  have hchart : ∀ᶠ y in 𝓝 w, Y (W y)=y := hw'.mono fun _ h => h.2.2.2.1
  have hkw (i) : IsAlgebraic (sampledField F (V w)) (w i:ℂ) := by
    have hk : AlgebraicOn F p B (fun x => Y x i) := by
      cases i using Fin.cases with
      | zero => simpa only [Y,pack,Fin.cons_zero] using hrow m
      | succ i => simpa only [Y,pack,Fin.cons_succ] using hobs i
    have hh := hk (V w)
    change IsAlgebraic _ (Y (W w) i:ℂ) at hh
    rwa [show Y (W w)=w from hwe] at hh
  refine on_curve (q:=q) (s:=s) hc ⟨hm,hm'⟩ hchart hwV hws hwf hwg ?_ ?_ hwd ?_
    (hw'.mono fun _ h => h.2.2.2.2.2.2.1) (hw'.mono fun _ h => h.2.2.2.2.2.2.2)
    ⟨i,hwi⟩ ⟨i',hwi'⟩ ?_ ?_
  · intro u h₁ h₂
    exact hreg (none,u) (hd u h₁ h₂)
  · intro u v hu hv hi
    exact (ht u v hu hv hi).imp (hreg (some false,u)) (hreg (some true,v))
  · apply fixed_date (f:=a) hchart
    filter_upwards [hw'] with y hy
    obtain ⟨hv,hy,⟨hyf,hyg⟩,_,hh',_⟩ := hy
    exact ⟨hv,row_analytic _ hy,analytic_observe _ hy,hyg.sub hyf,hh'⟩
  · intro u
    exact har u (V w) hkw ((row_analytic _ hws).comp hwW) (hrow u _) _
  intro z
  exact hap z (V w) hkw ((analytic_parameterEval _ _).comp hwW) (hpoly z _) _

#print axioms rank_near
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
