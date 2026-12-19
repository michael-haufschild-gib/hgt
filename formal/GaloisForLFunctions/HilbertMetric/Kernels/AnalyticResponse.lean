import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When bounded pointwise responses come from one analytic source

Given finitely many analytic rows in a real inner product space, the
minimum norm solution where it exists can be chosen meromorphically in
one parameter. Bounded realizations arbitrarily close to the collision
force an analytic realization on a full neighbourhood. No rank or
invertibility assumption is needed at the collision or away from it.
-/

open Filter Topology
open scoped RealInnerProductSpace
namespace HilbertMetric.AnalyticResponse
noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem analytic_inner {v w : ℝ → H} (hv : AnalyticAt ℝ v 0)
    (hw : AnalyticAt ℝ w 0) : AnalyticAt ℝ (fun t => ⟪v t,w t⟫) 0 := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  exact (L.analyticAt_bilinear (v 0,w 0)).comp (f := fun t => (v t,w t)) (hv.prod hw)

theorem meromorphic_inner {v w : ℝ → H} (hv : MeromorphicAt v 0)
    (hw : MeromorphicAt w 0) : MeromorphicAt (fun t => ⟪v t,w t⟫) 0 := by
  rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt] at hv hw ⊢
  obtain ⟨n,a,ha,h⟩ := hv
  obtain ⟨m,b,hb,g⟩ := hw
  refine ⟨n+m,_,analytic_inner ha hb,?_⟩
  filter_upwards [h,g,self_mem_nhdsWithin] with t ht hg ht0
  have hu : t - 0 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht0)
  rw [ht,hg,real_inner_smul_left,real_inner_smul_right,smul_eq_mul,zpow_add₀ hu,mul_assoc]

/-- The row operation kills the pivot without choosing coordinates in H. -/
private def remove (r v : H) : H := v - (⟪v,r⟫ / ⟪r,r⟫) • r

private def along (r : H) (b : ℝ) : H := (b / ⟪r,r⟫) • r

private theorem remove_ortho (r v : H) : ⟪remove r v,r⟫ = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  rw [remove,inner_sub_left,real_inner_smul_left,
    div_mul_cancel₀ _ (inner_self_ne_zero.mpr hr), sub_self]

private theorem along_eq {r y : H} {b : ℝ} (e : ⟪r,y⟫ = b) :
    ⟪r,along r b⟫ = b := by
  by_cases hr : r = 0
  · rw [← e,hr]
    simp
  rw [along,real_inner_smul_right,div_mul_cancel₀ _ (inner_self_ne_zero.mpr hr)]

private theorem remove_eq (r v y : H) :
    ⟪remove r v,y⟫ = ⟪v,y⟫ - ⟪v,along r ⟪r,y⟫⟫ := by
  rw [remove,along,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem remove_of_orthogonal (r v y : H) (h : ⟪r,y⟫ = 0) :
    ⟪remove r v,y⟫ = ⟪v,y⟫ := by
  rw [remove,inner_sub_left,real_inner_smul_left,h,mul_zero,sub_zero]

private theorem along_meromorphic {r : ℝ → H} {b : ℝ → ℝ} (hr : MeromorphicAt r 0)
    (hb : MeromorphicAt b 0) : MeromorphicAt (fun t => along (r t) (b t)) 0 :=
  (hb.div (meromorphic_inner hr hr)).smul hr

private theorem remove_meromorphic {r v : ℝ → H} (hr : MeromorphicAt r 0)
    (hv : MeromorphicAt v 0) : MeromorphicAt (fun t => remove (r t) (v t)) 0 :=
  hv.sub (along_meromorphic hr (meromorphic_inner hv hr))

/-- Matching on a finite family of labelled rows. -/
def Matches (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ) (t : ℝ) (x : H) : Prop :=
  ∀ i ∈ s, ⟪r i t,x⟫ = b i t

/-- Orthogonality to the simultaneous kernel makes the solution minimal.
We retain this invariant even for an inconsistent right hand side. -/
def Normal (s : Finset ι) (r : ι → ℝ → H) (t : ℝ) (x : H) : Prop :=
  ∀ z : H, (∀ i ∈ s, ⟪r i t,z⟫ = 0) → ⟪x,z⟫ = 0

private theorem normal_le {s : Finset ι} {r : ι → ℝ → H} {b : ι → ℝ → ℝ}
    {t : ℝ} {x y : H} (hx : Matches s r b t x) (hy : Matches s r b t y)
    (hn : Normal s r t x) : ‖x‖ ≤ ‖y‖ := by
  have h : ⟪x,y-x⟫ = 0 := by
    apply hn
    intro i hi
    rw [inner_sub_right,hy i hi,hx i hi,sub_self]
  have e := norm_add_sq_real x (y-x)
  rw [add_sub_cancel,h] at e
  nlinarith only [e,sq_nonneg ‖y-x‖,norm_nonneg y,norm_nonneg x]

/-- Gram elimination over real meromorphic germs, including rank changes.
The orthogonalized rows are allowed to be zero. -/
private theorem eliminate (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ)
    (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) :
    ∃ g : ℝ → H, MeromorphicAt g 0 ∧ (∀ t, Normal s r t (g t)) ∧
      ∀ t y, Matches s r b t y → Matches s r b t (g t) := by
  classical
  induction s using Finset.induction_on generalizing r b with
  | empty =>
    exact ⟨fun _ => 0, MeromorphicAt.const _ _,fun _ _ _ => inner_zero_left _,
      fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s hi ih =>
    let p := fun t => along (r i t) (b i t)
    let R := fun j t => remove (r i t) (r j t)
    let B := fun j t => b j t - ⟪r j t,p t⟫
    have hri := hr i (Finset.mem_insert_self _ _)
    have hp : MeromorphicAt p 0 := along_meromorphic hri (hb i (Finset.mem_insert_self _ _))
    have hR : ∀ j ∈ s, MeromorphicAt (R j) 0 :=
      fun j hj => remove_meromorphic hri (hr j (Finset.mem_insert_of_mem hj))
    have hB : ∀ j ∈ s, MeromorphicAt (B j) 0 := by
      intro j hj
      have h := Finset.mem_insert_of_mem (b := i) hj
      exact (hb j h).sub (meromorphic_inner (hr j h) hp)
    obtain ⟨g,hg,hn,he⟩ := ih R B hR hB
    refine ⟨fun t => p t+g t,hp.add hg,?_,?_⟩
    · intro t z hz
      have e := hz i (Finset.mem_insert_self _ _)
      have h : ⟪g t,z⟫ = 0 := by
        apply hn
        intro j hj
        rw [show R j t = remove (r i t) (r j t) from rfl,remove_of_orthogonal _ _ _ e]
        exact hz j (Finset.mem_insert_of_mem hj)
      rw [inner_add_left,h,show p t = along _ _ from rfl,along,real_inner_smul_left,e]
      simp
    · intro t y hy
      have hiy := hy i (Finset.mem_insert_self _ _)
      have hgz : ⟪r i t,g t⟫ = 0 := by
        rw [real_inner_comm]
        exact hn t _ (fun _ _ => remove_ortho _ _)
      have hsol : Matches s R B t y := by
        intro j hj
        change ⟪remove (r i t) (r j t),y⟫ = b j t - ⟪r j t,along (r i t) (b i t)⟫
        rw [remove_eq, hiy,hy j (Finset.mem_insert_of_mem hj)]
      intro j hj
      rw [inner_add_right]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hgz,add_zero]
        exact along_eq hiy
      · have h := he t y hsol j hj
        change ⟪remove (r i t) (r j t),g t⟫ = b j t - ⟪r j t,p t⟫ at h
        rw [remove_of_orthogonal _ _ _ hgz] at h
        rw [h, add_sub_cancel]

/-- At a feasible parameter the solution has minimum norm. -/
def Optimal (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ) (t : ℝ) (x : H) : Prop :=
  Matches s r b t x ∧ Normal s r t x

theorem Optimal.le {s : Finset ι} {r : ι → ℝ → H} {b : ι → ℝ → ℝ}
    {t : ℝ} {x y : H} (h : Optimal s r b t x) (hy : Matches s r b t y) : ‖x‖ ≤ ‖y‖ :=
  normal_le h.1 hy h.2

theorem Optimal.unique {s : Finset ι} {r : ι → ℝ → H} {b : ι → ℝ → ℝ}
    {t : ℝ} {x y : H} (hx : Optimal s r b t x) (hy : Optimal s r b t y) : x = y := by
  have h : ∀ i ∈ s, ⟪r i t,x-y⟫ = 0 := fun i hi => by
    rw [inner_sub_right,hx.1 i hi,hy.1 i hi,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,hx.2 _ h,hy.2 _ h,sub_self]

/-- A uniform bound on individually chosen witnesses at points accumulating
at zero. No compatibility of the choices is required. -/
def FrequentlyBounded (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ x : H, Matches s r b t x ∧ ‖x‖ ≤ C

/-- A single analytic germ producing the prescribed values on a deleted
neighbourhood. For analytic data this automatically includes the centre. -/
def Liftable (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → H, AnalyticAt ℝ g 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), Matches s r b t (g t)

theorem meromorphic_optimal (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ)
    (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (hb : ∀ i ∈ s, MeromorphicAt (b i) 0)
    (h : ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ y, Matches s r b t y) :
    ∃ g : ℝ → H, MeromorphicAt g 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (g t) := by
  obtain ⟨g,hg,hn,he⟩ := eliminate s r b hr hb
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), Matches s r b t (g t) := by
    unfold Matches
    apply (Finset.eventually_all s).mpr
    intro i hi
    have hd := (meromorphic_inner (hr i hi) hg).sub (hb i hi)
    have hz : ∃ᶠ t in 𝓝[≠] (0:ℝ), ⟪r i t,g t⟫ - b i t = 0 := by
      apply h.mono
      rintro t ⟨y,hy⟩
      exact sub_eq_zero.mpr (he t y hy i hi)
    exact (hd.frequently_zero_iff_eventuallyEq_zero.mp hz).mono fun _ h => sub_eq_zero.mp h
  exact ⟨g,hg,hm.mono fun t h => ⟨h,hn t⟩⟩

/-- An accumulating set of bounded witnesses removes any pole from the
minimum norm solution. -/
theorem analytic_optimal (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ)
    (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (hb : ∀ i ∈ s, MeromorphicAt (b i) 0)
    (h : FrequentlyBounded s r b) :
    ∃ g : ℝ → H, AnalyticAt ℝ g 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (g t) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨g,hg,he⟩ := meromorphic_optimal s r b hr hb
    (hC.mono fun _ ⟨y,hy,_⟩ => ⟨y,hy⟩)
  have ho : 0 ≤ meromorphicOrderAt g 0 := by
    by_contra! hneg
    have hlim := tendsto_norm_atTop_iff_cobounded.mpr
      ((tendsto_cobounded_iff_meromorphicOrderAt_neg hg).mpr hneg)
    obtain ⟨t,⟨y,hy,hyC⟩,ht,htC⟩ :=
      (hC.and_eventually (he.and (hlim.eventually_gt_atTop C))).exists
    exact htC.not_ge ((ht.le hy).trans hyC)
  obtain ⟨x,hx,heq⟩ := hg.meromorphicOrderAt_nonneg_iff.mp ho
  refine ⟨x,hx,?_⟩
  filter_upwards [he,heq] with t ht e
  rw [← e]
  exact ht

theorem Liftable.frequentlyBounded {s : Finset ι} {r : ι → ℝ → H} {b : ι → ℝ → ℝ}
    (h : Liftable s r b) : FrequentlyBounded s r b := by
  obtain ⟨g,hg,he⟩ := h
  have hb := hg.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖g 0‖))
  refine ⟨‖g 0‖+1,Eventually.frequently ?_⟩
  filter_upwards [he,hb.filter_mono nhdsWithin_le_nhds] with t ht h
  exact ⟨g t,ht,h.le⟩

theorem liftable_iff (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ)
    (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) :
    Liftable s r b ↔ FrequentlyBounded s r b := by
  refine ⟨Liftable.frequentlyBounded,fun h => ?_⟩
  obtain ⟨g,hg,he⟩ := analytic_optimal s r b hr hb h
  exact ⟨g,hg,he.mono fun _ h => h.1⟩

/-- For analytic measurements, a single analytic witness through the
collision exists exactly when pointwise solutions stay bounded on some
set accumulating there. -/
theorem analytic_lift_iff (s : Finset ι) (r : ι → ℝ → H) (b : ι → ℝ → ℝ)
    (hr : ∀ i ∈ s, AnalyticAt ℝ (r i) 0) (hb : ∀ i ∈ s, AnalyticAt ℝ (b i) 0) :
    (∃ g : ℝ → H, AnalyticAt ℝ g 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), Matches s r b t (g t)) ↔
    FrequentlyBounded s r b := by
  rw [← liftable_iff s r b (fun i hi => (hr i hi).meromorphicAt)
    (fun i hi => (hb i hi).meromorphicAt)]
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,he.filter_mono nhdsWithin_le_nhds⟩
  rintro ⟨g,hg,he⟩
  have h0 : Matches s r b 0 (g 0) := by
    intro i hi
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_nhdsWithin_of_tendsto_nhds (analytic_inner (hr i hi) hg).continuousAt.tendsto)
      (tendsto_nhdsWithin_of_tendsto_nhds (hb i hi).continuousAt.tendsto)
      (he.mono fun _ h => h i hi)
  refine ⟨g,hg,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
  by_cases e : t = 0
  · rwa [e]
  · exact ht (Set.mem_compl_singleton_iff.mpr e)

end
end HilbertMetric.AnalyticResponse
