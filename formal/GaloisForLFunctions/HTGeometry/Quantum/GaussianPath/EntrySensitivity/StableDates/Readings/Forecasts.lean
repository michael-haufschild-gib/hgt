import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Readings.Sections
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Mul
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Forecast

/-! # Homogeneous dates and lifted readings on a Gaussian prefix -/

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
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with a ha
    exact hg x a ha
  have he := ((hasDerivAt_id' (1:ℝ)).mul h').unique hc
  simp only [Function.comp_apply,one_mul,one_smul] at he
  linarith only [he]

def Valid (g : Coords n → ℝ) (x : Coords n) := g x ≠ 0 ∧ AnalyticAt ℝ g x

/-- For fixed readings, dates and a test, any failure of a density
conclusion must be at a zero or a nonanalytic point of the date. -/
theorem test_date {k : ℕ} {c : Fin r → Fin (2^(k+3)) → ℝ}
    (hr : r ≤ 2*(k+3)-1) (hc : independentModConstants c)
    {g : (SpectralJets.Coordinates (k+3) → ℝ) → ℝ} (hg : Covariant g)
    {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      Valid g (sample k ω) → Free N (g (sample k ω)) (observables k c ω) := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Longitudinal (k+1)) := by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨x,hx,hf⟩ := field_rank_witness a a.injective
  have h := gaussian_pairing k (fieldWords (k+1) a) c hc x hx hf
  let B := directions (field (k+1) ∘ a)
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
    (hr : r ≤ 2*(k+3)-1) (hc : independentModConstants c)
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
theorem gaussian_readings {m : ℕ → ℕ} (hr : ∀ k, m k ≤ 2*(k+3)-1)
    {c : ∀ k, Fin (m k) → Fin (2^(k+3)) → ℝ} (hc : ∀ k, independentModConstants (c k))
    {N : ∀ k, Set (ℝ × Coords (m k))} (hN : ∀ k, volume (N k) = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Across (k:=k) (fun v => Free (N k) v (observables k (c k) ω)) (sample k ω) := by
  filter_upwards [gaussian_stable_dates,
    ae_all_iff.mpr (fun k => tests (hr k) (hc k) (hN k))] with ω h h'
  filter_upwards [h] with k hk
  obtain ⟨hp,ha,hw⟩ := hk
  refine ⟨(h' k).1 ⟨hp.ne',ha⟩,?_⟩
  intro s hs
  obtain ⟨h₀,h₁,h₂,_⟩ := hw s hs
  have hh : 0 < elapsed (k+1) s (sample k ω) := h₀
  rw [gap_eq,sub_pos] at hh
  exact ⟨((h' k).2 s).1 ⟨(hp.trans hh).ne',h₁⟩,((h' k).2 s).2 ⟨h₀.ne',h₂⟩⟩
end

/-! ## One indispensable reading for all exact forecasts at a first contact -/

noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PathMonodromy SpectralJets.IsospectralFrames
open private forecast_graph from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Forecast

def graphs (F : ℕ → Coords r → ℝ) : Set (ℝ × Coords r) :=
  ⋃ b, {p | p.1 = F b p.2}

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
    (hr : 0 < r) (h : Free (graphs F) v z) : Essential F v (v • z) := by
  obtain ⟨j,hj⟩ := h
  have h₁ : ∃ i : Fin r, ∀ᵐ t : ℝ ∂volume, ∀ b, v ≠ F b (v • z+t • axis (some i)) := by
    cases j with
    | some i =>
      refine ⟨i,?_⟩
      filter_upwards [hj] with t ht b he
      exact ht (mem_iUnion_of_mem b he)
    | none =>
      obtain ⟨t,ht⟩ := hj.exists
      simp only [axis,smul_zero,add_zero] at ht
      exact ⟨⟨0,hr⟩,ae_of_all _ fun _ b he => ht (mem_iUnion_of_mem b he)⟩
  obtain ⟨i,hi⟩ := h₁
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
indispensable phase lift. The predictor and its support can be selected
after the entire record is known. -/
theorem gaussian_essential {m : ℕ → ℕ} (hr : ∀ k, 0 < m k ∧ m k ≤ 2*(k+3)-1)
    {c : ∀ k, Fin (m k) → Fin (2^(k+3)) → ℝ} (hc : ∀ k, independentModConstants (c k))
    {F : ∀ k, ℕ → Coords (m k) → ℝ} (hF : ∀ k b, Measurable (F k b)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Across (k:=k) (fun v => Essential (F k) v (v • observables k (c k) ω)) (sample k ω) := by
  have hn (k : ℕ) : volume (graphs (F k)) = 0 :=
    measure_iUnion_null fun b => forecast_graph (hF k b)
  filter_upwards [gaussian_readings (fun k => (hr k).2) hc hn] with ω h
  filter_upwards [h] with k hk
  exact ⟨needed (hr k).1 hk.1,fun s hs =>
    ⟨needed (hr k).1 (hk.2 s hs).1,needed (hr k).1 (hk.2 s hs).2⟩⟩
end

#print axioms radial
#print axioms test_date
#print axioms gaussian_readings
#print axioms Essential.no_disjoint
#print axioms gaussian_essential
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
