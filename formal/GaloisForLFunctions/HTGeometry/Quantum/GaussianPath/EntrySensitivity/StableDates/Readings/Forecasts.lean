import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Physical
import Mathlib.Analysis.Calculus.Deriv.Mul
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Forecast

/-! # Replacing a reading by a date

The date differential either sees a new field direction or already
sees a combination of the measured fields. In the latter case one
free translation in reading space restores full rank. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
noncomputable section
open Set Filter MeasureTheory Topology
abbrev Coords (n : ℕ) := Fin n → ℝ
variable {n r : ℕ}

/-- A coordinate direction or no displacement. -/
def axis : Option (Fin n) → Coords n
  | none => 0
  | some i => Pi.single i 1

private theorem detects (l : Coords n →ₗ[ℝ] ℝ)
    {x : Coords n} (hx : l x ≠ 0) : ∃ i : Fin n, l (axis (some i)) ≠ 0 := by
  have he : ∑ i, x i • axis (some i) = x := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  by_contra! h
  apply hx
  rw [←he,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero]

def tilt (B : Coords r →L[ℝ] Coords n) (a : Coords n) :
    (ℝ × Coords r) →L[ℝ] (Coords n × ℝ) :=
  let f := ContinuousLinearMap.fst ℝ ℝ (Coords r)
  let g := ContinuousLinearMap.snd ℝ ℝ (Coords r)
  ((B.comp g) + f.smulRight a).prod f

/-- Injectivity test for a choice of physical and reading axes. -/
def Separates (B : Coords r →L[ℝ] Coords n)
    (d : Coords n →L[ℝ] ℝ) (L : Coords n →L[ℝ] Coords r) (a : Coords n) (b : Coords r) :=
  ∀ (s : ℝ) (v : Coords r), d (B v + s • a) = 0 →
    L (B v + s • a) + s • b = 0 → s = 0 ∧ v = 0

theorem choice_of_axes {B : Coords r →L[ℝ] Coords n}
    {d : Coords n →L[ℝ] ℝ} {L : Coords n →L[ℝ] Coords r}
    {x : Coords n} (hx : d x ≠ 0) (hi : Function.Injective (L.comp B)) :
    ∃ i j, (0 < r → j ≠ none) ∧ Separates B d L (axis i) (axis j) := by
  have hz := (injective_iff_map_eq_zero _).mp hi
  by_cases h : ∀ v, d (B v) = 0
  · obtain ⟨i,hi'⟩ := detects d.toLinearMap (x:=x) hx
    change d (axis (some i)) ≠ 0 at hi'
    let j : Option (Fin r) := if hr : 0 < r then some ⟨0,hr⟩ else none
    refine ⟨some i,j,fun hr => by simp [j,hr],?_⟩
    intro s v hd hl
    rw [map_add,h,zero_add,map_smul,smul_eq_mul] at hd
    have hs := (mul_eq_zero.mp hd).resolve_right hi'
    refine ⟨hs,hz v ?_⟩
    change L (B v) = 0
    simpa only [hs,zero_smul,add_zero] using hl
  push Not at h
  obtain ⟨v,hv⟩ := h
  let e := LinearEquiv.ofInjectiveEndo (L.comp B).toLinearMap hi
  let l := (d.comp B).toLinearMap.comp e.symm.toLinearMap
  have hl : l (e v) ≠ 0 := by
    change d (B (e.symm (e v))) ≠ 0
    rwa [e.symm_apply_apply]
  obtain ⟨i,hi'⟩ := detects l hl
  refine ⟨none,some i,fun _ => Option.some_ne_none _,?_⟩
  intro s w hd he
  change d (B w + s • (0 : Coords n)) = 0 at hd
  change L (B w + s • (0 : Coords n)) + s • axis (some i) = 0 at he
  rw [smul_zero,add_zero] at hd he
  have hw : l (L (B w)) = 0 := by
    change d (B (e.symm (e w))) = 0
    rwa [e.symm_apply_apply]
  have hs := congrArg l he
  rw [map_add,hw,zero_add,map_smul,smul_eq_mul,map_zero] at hs
  have hs' := (mul_eq_zero.mp hs).resolve_right hi'
  refine ⟨hs',hz w ?_⟩
  rwa [hs',zero_smul,add_zero] at he
end

/-! ## Absolute continuity after at most one random translation

A null test can be used even with a date selected from the field.
At most one measured coordinate needs to be translated. -/

noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PathMonodromy

def report (g : Coords n → ℝ) (u : Coords n → Coords r) (b : Coords r)
    (p : Coords n × ℝ) := (g p.1,g p.1 • u p.1 + p.2 • b)

def admissible (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) (a : Coords n) (b : Coords r) (x : Coords n) :=
  ∃ d A, HasStrictFDerivAt g d x ∧ HasStrictFDerivAt u A x ∧
    Separates B d (g x • A) a b

theorem lifted {g : Coords n → ℝ} {u : Coords n → Coords r}
    {B : Coords r →L[ℝ] Coords n} {x a : Coords n} {b : Coords r}
    (h : admissible g u B a b x) (t : ℝ) :
    ∃ C, HasStrictFDerivAt (report g u b) C (x,t) ∧ Function.Injective (C.comp (tilt B a)) := by
  obtain ⟨d,A,hd,hA,hi⟩ := h
  have hp := hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have ht := hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=(x,t))
  have hf := hd.comp (x,t) hp
  have hu := hA.comp (x,t) hp
  refine ⟨_,hf.prodMk ((hf.smul hu).add (ht.smul_const b)),?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,v⟩ h
  change (d (B v + s • a),
    g x • A (B v + s • a) + d (B v + s • a) • u x + s • b) = (0,0) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [h₁,zero_smul,add_zero] at h₂
  obtain ⟨hs,hv⟩ := hi s v h₁ h₂
  rw [hs,hv]
  rfl

theorem ae_sections (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume : Measure (Coords n)), ∀ i j,
      admissible g u B (axis i) (axis j) x →
      ∀ᵐ t : ℝ ∂volume, report g u (axis j) (x,t) ∉ N := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  letI : Measure.IsAddHaarMeasure (volume : Measure (Coords n × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Coords r)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let S := {p : Coords n × ℝ | admissible g u B (axis i) (axis j) p.1}
  have hn : volume (report g u (axis j) ⁻¹' N ∩ S) = 0 :=
    submersion_null (tilt B (axis i)) (fun p hp => lifted hp p.2) hN
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hn)] with x hx h
  filter_upwards [hx] with t ht
  exact fun hh => ht ⟨hh,h⟩

/-- A translated record avoiding a test almost surely in its auxiliary parameter.
The unmodified coordinates are retained on that whole section. -/
def Free (N : Set (ℝ × Coords r)) (v : ℝ) (z : Coords r) :=
  ∃ j : Option (Fin r), (0 < r → j ≠ none) ∧ ∀ᵐ t : ℝ ∂volume, (v,v • z + t • axis j) ∉ N

theorem ae_free (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume : Measure (Coords n)), ∀ (d : Coords n →L[ℝ] ℝ) (A : Coords n →L[ℝ] Coords r),
      HasStrictFDerivAt g d x → HasStrictFDerivAt u A x → d x ≠ 0 →
      g x ≠ 0 → Function.Injective (A.comp B) → Free N (g x) (u x) := by
  filter_upwards [ae_sections g u B hN] with x hx d A hd ha hdx hg hi
  have hl : Function.Injective ((g x • A).comp B) :=
    (smul_right_injective (Coords r) hg).comp hi
  obtain ⟨i,j,hj,hij⟩ := choice_of_axes hdx hl
  exact ⟨j,hj,hx i j ⟨d,A,hd,ha,hij⟩⟩
end

#print axioms choice_of_axes
#print axioms ae_free
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings

/-! ## Homogeneous dates and lifted readings on a Gaussian prefix -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PathMonodromy SpectralJets.IsospectralFrames

def Covariant (g : Coords n → ℝ) :=
  ∀ x : Coords n, ∀ a > (0:ℝ), a*g (a • x)=g x

/-- The differential is nonzero at every differentiability point with
nonzero date. This uses the actual recomputed date along the ray. -/
theorem radial {g : Coords n → ℝ} (hg : Covariant g)
    {x : Coords n} {d : Coords n →L[ℝ] ℝ} (hd : HasStrictFDerivAt g d x) :
    d x = -g x := by
  have h := (hasDerivAt_id' (1:ℝ)).smul_const x
  rw [one_smul] at h
  have h' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 h (one_smul ℝ x).symm
  have hc : HasDerivAt (fun a : ℝ => a*g (a • x)) 0 1 := by
    apply (hasDerivAt_const (1:ℝ) (g x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with a ha
    exact hg x a ha
  have he := ((hasDerivAt_id' (1:ℝ)).mul h').unique hc
  simp only [Function.comp_apply,one_mul,one_smul] at he
  linarith only [he]

def Valid (g : Coords n → ℝ) (x : Coords n) := g x ≠ 0 ∧ AnalyticAt ℝ g x

/-- For fixed readings, dates and a test, any failure of a density
conclusion must be at a zero or a nonanalytic point of the date. -/
theorem test_date {k : ℕ} {c : Fin r → Fin (2^(k+3)) → ℝ}
    (hr : r ≤ Dimers.width (k+3)) (hc : independentModConstants c)
    {g : (SpectralJets.Coordinates (k+3) → ℝ) → ℝ} (hg : Covariant g)
    {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      Valid g (sample k ω) → Free N (g (sample k ω)) (observables k c ω) := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Dimers.Sensor (k+1)) := by
    rwa [Fintype.card_fin,Dimers.room]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨x,hx,hf⟩ := Dimers.paired_witness a a.injective
  have h := gaussian_pairing k (Dimers.words a) c hc x hx hf
  let B := directions (Dimers.axis (k+1) ∘ a)
  have hh := (prefix_density k).ae
    (ae_free g (readings (chainPauliFin_isHermitian (k+3)) c) B hN)
  filter_upwards [simple_prefix,h,hh] with ω hs hω ht hv
  obtain ⟨A,hA,hi⟩ := submersion_readings _ (hs k) _ c (hω 1)
  have hd := hv.2.hasStrictFDerivAt
  exact ht _ _ hd hA (by rw [radial hg hd]; exact neg_ne_zero.mpr hv.1) hv.1 hi
end

/-! ## Lifted records at the two first dates and their difference

A single family of observables suffices for the crossing, every
first circuit entry and every elapsed wait on this same prefix. -/

noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PrescribedTimes PathMonodromy SpectralJets.IsospectralFrames

abbrev target (n : ℕ) := nearHilbertContinuousCircuitBudget (n+2)
abbrev elapsed (n s : ℕ) := crossingWait n (target n) s

theorem gap_eq (n s : ℕ) (x : X n) :
    elapsed n s x=absolute n s x-initial n x := rfl

private theorem start_cov (n : ℕ) : Covariant (initial n) :=
  fun x _ ha => smul_crossingOrigin n _ _ ha x

private theorem delay_cov (n s : ℕ) : Covariant (elapsed n s) :=
  fun x _ ha => smul_crossingWait n _ s ha x

theorem finish_cov (n s : ℕ) : Covariant (absolute n s) := by
  intro x a ha
  have h := delay_cov n s x a ha
  rw [gap_eq,mul_sub,start_cov n x a ha,gap_eq] at h
  linarith only [h]

def Across {k : ℕ} (R : ℝ → Prop) (x : X (k+1)) :=
  R (initial (k+1) x) ∧ ∀ s ≤ target (k+1),
    R (absolute (k+1) s x) ∧ R (elapsed (k+1) s x)

private theorem tests {k : ℕ} {c : Fin r → Fin (2^(k+3)) → ℝ}
    (hr : r ≤ Dimers.width (k+3)) (hc : independentModConstants c)
    {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      let x := sample k ω
      let good := fun v => Free N v (observables k c ω)
      (Valid (initial (k+1)) x → good (initial (k+1) x)) ∧
      ∀ s : ℕ, (Valid (absolute (k+1) s) x → good (absolute (k+1) s x)) ∧
        (Valid (elapsed (k+1) s) x → good (elapsed (k+1) s x)) := by
  filter_upwards [test_date hr hc (start_cov (k+1)) hN,
    ae_all_iff.mpr (fun s => test_date hr hc (finish_cov (k+1) s) hN),
    ae_all_iff.mpr (fun s => test_date hr hc (delay_cov (k+1) s) hN)]
    with ω h h' h'' using ⟨h,fun s => ⟨h' s,h'' s⟩⟩

/-- Any prescribed null test on the date and all its lifted readings
is missed after translating at most one coordinate by almost any amount.
The coordinate may depend on the selected first contact. -/
theorem gaussian_readings {m : ℕ → ℕ} (hr : ∀ k, m k ≤ Dimers.width (k+3))
    {c : ∀ k, Fin (m k) → Fin (2^(k+3)) → ℝ} (hc : ∀ k, independentModConstants (c k))
    {N : ∀ k, Set (ℝ × Coords (m k))} (hN : ∀ k, volume (N k) = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Across (k:=k) (fun v => v ≠ 0 ∧ Free (N k) v (observables k (c k) ω)) (sample k ω) := by
  filter_upwards [gaussian_stable_dates,
    ae_all_iff.mpr (fun k => tests (hr k) (hc k) (hN k))] with ω h h'
  filter_upwards [h] with k hk
  obtain ⟨hp,ha,hw⟩ := hk
  refine ⟨⟨hp.ne',(h' k).1 ⟨hp.ne',ha⟩⟩,?_⟩
  intro s hs
  obtain ⟨h₀,h₁,h₂,_⟩ := hw s hs
  have hh : 0 < elapsed (k+1) s (sample k ω) := h₀
  rw [gap_eq,sub_pos] at hh
  exact ⟨⟨(hp.trans hh).ne',((h' k).2 s).1 ⟨(hp.trans hh).ne',h₁⟩⟩,
    ⟨h₀.ne',((h' k).2 s).2 ⟨h₀.ne',h₂⟩⟩⟩
end

/-! ## One indispensable reading for all exact forecasts at a first contact -/

noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PathMonodromy SpectralJets.IsospectralFrames
open private forecast_graph from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Forecast

def graphs (F : ℕ → Coords r → ℝ) : Set (ℝ × Coords r) :=
  ⋃ b, {p | p.1 = F b (p.1⁻¹ • p.2)}

/-- Undo the time factor on each nonzero slice. A predictor of
the date from unscaled energies can genuinely succeed, e.g. from
a closing scalar gap and its winding number. -/
private theorem unscaled {F : Coords r → ℝ} (hf : Measurable F) :
    volume {p : ℝ × Coords r | p.1 = F (p.1⁻¹ • p.2)} = 0 := by
  have he : MeasurableSet {p : ℝ × Coords r | p.1 = F p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  have he' : MeasurableSet {p : ℝ × Coords r | p.1 = F (p.1⁻¹ • p.2)} :=
    measurableSet_eq_fun measurable_fst (hf.comp (by fun_prop))
  have h := forecast_graph hf
  rw [Measure.volume_eq_prod,Measure.measure_prod_null he] at h
  rw [Measure.volume_eq_prod,Measure.measure_prod_null he']
  have hn : ∀ᵐ v : ℝ ∂volume, v ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:ℝ))
  filter_upwards [h,hn] with v hv hn
  change volume {z : Coords r | v=F z}=0 at hv
  change volume ((fun z : Coords r => v⁻¹ • z) ⁻¹' {z | v=F z})=0
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hn),hv,mul_zero]

/-- The forecast uses no coordinates outside S on the fiber through z. -/
def Uses (F : Coords r → ℝ) (S : Set (Fin r)) (z : Coords r) :=
  ∀ y, (∀ i ∈ S, y i=z i) → F y=F z

/-- A common coordinate is indispensable to every successful forecast.
At the actual record, even the set of readings on its coordinate line
which preserve a successful forecast has length zero. -/
def Essential (F : ℕ → Coords r → ℝ) (v : ℝ) (z : Coords r) :=
  ∃ i : Fin r, (∀ᵐ t : ℝ ∂volume, ∀ b, v ≠ F b (z + t • axis (some i))) ∧
    ∀ b, v = F b z → ∀ S, Uses (F b) S z → i ∈ S

private theorem needed {v : ℝ} {z : Coords r} {F : ℕ → Coords r → ℝ}
    (hr : 0 < r) (hv : v ≠ 0) (h : Free (graphs F) v z) : Essential F v z := by
  obtain ⟨j,hne,hj⟩ := h
  obtain ⟨i,rfl⟩ := Option.ne_none_iff_exists'.mp (hne hr)
  have hh : ∀ᵐ t : ℝ ∂volume, (v,v • z+(v*t) • axis (some i)) ∉ graphs F := by
    let S := (fun t : ℝ => (v,v • z+t • axis (some i))) ⁻¹' graphs F
    have hs : volume S = 0 := measure_eq_zero_iff_ae_notMem.mpr hj
    have ht : volume ((fun t : ℝ => v • t) ⁻¹' S)=0 := by
      rw [Measure.addHaar_preimage_smul volume hv,hs,mul_zero]
    exact measure_eq_zero_iff_ae_notMem.mp ht
  have hi : ∀ᵐ t : ℝ ∂volume, ∀ b, v ≠ F b (z+t • axis (some i)) := by
    filter_upwards [hh] with t ht b he
    apply ht
    apply mem_iUnion.mpr
    refine ⟨b,?_⟩
    change v=F b (v⁻¹ • (v • z+(v*t) • axis (some i)))
    rw [mul_smul,←smul_add,inv_smul_smul₀ hv]
    exact he
  refine ⟨i,hi,?_⟩
  intro b hb S hS
  by_contra h
  obtain ⟨t,ht⟩ := hi.exists
  apply ht b
  refine hb.trans (hS _ ?_).symm
  intro j hj
  have hji : j ≠ i := fun h' => h (h' ▸ hj)
  simp only [axis,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hji,smul_zero,add_zero]

theorem Essential.no_disjoint {F : ℕ → Coords r → ℝ} {v : ℝ} {z : Coords r}
    (h : Essential F v z) {p q : ℕ} {S T : Set (Fin r)} (hp : Uses (F p) S z)
    (hq : Uses (F q) T z) (hd : Disjoint S T) (he : v=F p z) : v ≠ F q z := by
  obtain ⟨i,_,hi⟩ := h
  exact fun h' => Set.disjoint_left.mp hd (hi _ he _ hp) (hi _ h' _ hq)

/-- At the first crossing, every first entry and every elapsed wait,
all exact predictors from a prescribed countable family share one
indispensable energy reading. The predictor and its support can be selected
after the entire record is known. -/
theorem gaussian_essential {m : ℕ → ℕ} (hr : ∀ k, 0 < m k ∧ m k ≤ Dimers.width (k+3))
    {c : ∀ k, Fin (m k) → Fin (2^(k+3)) → ℝ} (hc : ∀ k, independentModConstants (c k))
    {F : ∀ k, ℕ → Coords (m k) → ℝ} (hF : ∀ k b, Measurable (F k b)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Across (k:=k) (fun v => Essential (F k) v (observables k (c k) ω)) (sample k ω) := by
  have hn (k : ℕ) : volume (graphs (F k)) = 0 :=
    measure_iUnion_null fun b => unscaled (hF k b)
  filter_upwards [gaussian_readings (fun k => (hr k).2) hc hn] with ω h
  filter_upwards [h] with k hk
  exact ⟨needed (hr k).1 hk.1.1 hk.1.2,fun s hs =>
    ⟨needed (hr k).1 (hk.2 s hs).1.1 (hk.2 s hs).1.2,
      needed (hr k).1 (hk.2 s hs).2.1 (hk.2 s hs).2.2⟩⟩
end

#print axioms radial
#print axioms test_date
#print axioms gaussian_readings
#print axioms Essential.no_disjoint
#print axioms gaussian_essential
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
