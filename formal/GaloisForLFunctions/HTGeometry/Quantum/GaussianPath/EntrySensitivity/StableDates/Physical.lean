import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Contacts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Analyticity of first passages on the physical field space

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
      rw [RingHom.id_apply,numberedGenerator_smul,Complex.real_smul] }
  have hA : AnalyticAt ℝ (fun p : X n × ℝ => numberedGenerator n p.1) z :=
    (A.toContinuousLinearMap.analyticAt _).comp (f:=Prod.fst) analyticAt_fst
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp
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
  have ha : ∀ᶠ p in 𝓝 (x,a), (r:ℝ)<pathGateDistance n s p.1 p.2 :=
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
    (hp : ∀ t∈Ico 0 σ, pathGateDistance n j x t < 9/80) :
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
  have hb (t : ℝ) (ht : t∈Ico 0 σ) : pathGateDistance n P x t<9/80 := by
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
    (by norm_num : (0:ℝ)<1/10) hout).1
  exact ⟨sub_pos.mpr ha,returned (hr n) hi s hout⟩
end

#print axioms regular_ae
#print axioms Regular.crossing
#print axioms Regular.entry
#print axioms gaussian_stable_dates
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
