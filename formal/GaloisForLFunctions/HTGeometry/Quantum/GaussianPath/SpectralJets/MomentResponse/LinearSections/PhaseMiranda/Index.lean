import GaloisForLFunctions.HTGeometry.PoincareMiranda
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Grid
import Mathlib.Topology.MetricSpace.HausdorffDimension
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Shapes
import Mathlib.Topology.Algebra.Order.Floor

/-! # A near-identity map cannot use too few real parameters

The discrete part of the parametrization may change arbitrarily.
Only the map represented by those parameters needs to be continuous. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}

def box (d : ℕ) (ρ : ℝ) := {x : Inputs d | ∀ j, |x j| ≤ ρ}

private def spread (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Inputs d :=
  fun i => ρ*(2*x i-1)

private theorem spread_mem (hp : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) : spread ρ x ∈ box d ρ := by
  intro i
  rw [spread,abs_mul,abs_of_pos hp]
  have h : |2*x i-1| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(hx i).1],by linarith only [(hx i).2]⟩
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (mul_one _)

/-- The image covers the smaller cube even if all information about
the displacement, except its size on the faces, has been discarded. -/
theorem covers {F : Inputs d → Inputs d} (hp : 0 < ρ)
    (hc : ContinuousOn F (box d ρ))
    (ha : ∀ x ∈ box d ρ, ∀ j, |F x j-x j| ≤ ρ/2)
    {b : Inputs d} (hb : ‖b‖ ≤ ρ/2) : ∃ x ∈ box d ρ, F x=b := by
  let G (x : EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (fun j => F (spread ρ x) j-b j)
  have hs : Continuous (spread (d:=d) ρ) :=
    continuous_pi fun i => continuous_const.mul
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)).sub continuous_const)
  have hf := hc.comp hs.continuousOn (s:=unitCube d) (fun _ hx => spread_mem hp hx)
  have hg : ContinuousOn G (unitCube d) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (show
      ContinuousOn (fun x => F (spread ρ x)-b) (unitCube d) from hf.sub continuousOn_const)
  have step (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ unitCube d) (j : Fin d) :
      |G x j - spread ρ x j| ≤ ρ := by
    change |F (spread ρ x) j-b j-spread ρ x j| ≤ ρ
    rw [sub_right_comm]
    have h : |b j| ≤ ρ/2 := (norm_le_pi_norm b j).trans hb
    exact (abs_sub ..).trans ((add_le_add (ha _ (spread_mem hp hx) j) h).trans_eq (add_halves ρ))
  have hn (x) (hx : x ∈ unitCube d) (j) (hj : x j=0) : G x j ≤ 0 := by
    have h := (abs_le.mp (step x hx j)).2
    rw [spread,hj] at h
    linarith only [h]
  have hp' (x) (hx : x ∈ unitCube d) (j) (hj : x j=1) : 0 ≤ G x j := by
    have h := (abs_le.mp (step x hx j)).1
    rw [spread,hj] at h
    linarith only [h]
  obtain ⟨x,hx,he⟩ := poincare_miranda hg hn hp'
  exact ⟨spread ρ x,spread_mem hp hx,funext fun i => sub_eq_zero.mp (he i)⟩

/-- Countably many smooth families with fewer than d real parameters
cannot represent a continuous map uniformly close to identity. -/
theorem obstruction {I J : Type} [Countable I] [Fintype J] {F : Inputs d → Inputs d}
    (hp : 0 < ρ) (hq : Fintype.card J < d) (hc : ContinuousOn F (box d ρ))
    (ha : ∀ x ∈ box d ρ, ∀ j, |F x j-x j| ≤ ρ/2)
    (f : I → (J → ℝ) → Inputs d) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (h : ∀ x ∈ box d ρ, ∃ i u, f i u=F x) : False := by
  have hsmall : dimH (⋃ i, range (f i)) ≤ Module.finrank ℝ (J → ℝ) := by
    rw [dimH_iUnion]
    exact iSup_le fun i => (hf i).dimH_range_le
  have hdim : Module.finrank ℝ (J → ℝ) < Module.finrank ℝ (Inputs d) := by
    simpa only [Inputs,Module.finrank_pi,Fintype.card_fin] using hq
  have hd := dense_compl_of_dimH_lt_finrank (hsmall.trans_lt (Nat.cast_lt.mpr hdim))
  obtain ⟨b,hb,hr⟩ := hd.exists_dist_lt 0 (half_pos hp)
  rw [dist_zero_left] at hr
  obtain ⟨x,hx,rfl⟩ := covers hp hc ha hr.le
  obtain ⟨i,u,hu⟩ := h x hx
  exact hb (mem_iUnion.mpr ⟨i,u,hu⟩)

#print axioms obstruction

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Gluing records of turns across changing cuts

Use a cut only when no energy phase hits it. The cut's weight
vanishes on its jump set, so the weighted moments are continuous
even when several winding labels change together. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open Finset
open scoped BigOperators
variable {I : Type} [Fintype I]
variable {X : Type} [TopologicalSpace X] {S : Set X}

def Hit (a : ℝ) (z : I → ℝ) := ∃ i m, z i-a = ((m:ℤ):ℝ)
def label (a : ℝ) (z : I → ℝ) (i : I) := ⌊z i-a⌋
def weight (a : ℝ) (z : I → ℝ) := ∏ i, |Real.sin ((z i-a)*Real.pi)|

theorem weight_nn (a : ℝ) (z : I → ℝ) : 0 ≤ weight a z :=
  prod_nonneg fun _ _ => abs_nonneg _

theorem weight_zero (a : ℝ) (z : I → ℝ) : weight a z = 0 ↔ Hit a z := by
  classical
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp (abs_eq_zero.mp hi)
    exact ⟨i,m,mul_right_cancel₀ Real.pi_pos.ne' hm.symm⟩
  rintro ⟨i,m,hm⟩
  exact prod_eq_zero (mem_univ i) (abs_eq_zero.mpr (Real.sin_eq_zero_iff.mpr
    ⟨m,congrArg (· * Real.pi) hm.symm⟩))

theorem weight_continuous (a : ℝ) {z : X → I → ℝ} (hz : ContinuousOn z S) :
    ContinuousOn (fun x => weight a (z x)) S := by
  unfold weight
  refine continuousOn_finsetProd _ fun i _ => ?_
  exact (Real.continuous_sin.comp_continuousOn
    (((continuousOn_pi.mp hz i).sub continuousOn_const).mul continuousOn_const)).abs

private theorem label_stable {a : ℝ} {z : X → I → ℝ} (hz : ContinuousOn z S)
    {x : X} (hx : x ∈ S) (h : ¬ Hit a (z x)) :
    ∀ᶠ y in 𝓝[S] x, label a (z y) = label a (z x) := by
  have each (i : I) : ∀ᶠ y in 𝓝[S] x, label a (z y) i = label a (z x) i := by
    have ht : Tendsto (fun y => z y i-a) (𝓝[S] x) (𝓝 (z x i-a)) :=
      ((continuousOn_pi.mp hz i).sub continuousOn_const) x hx
    have hl : (⌊z x i-a⌋:ℝ) < z x i-a :=
      (Int.floor_le _).lt_of_ne fun he => h ⟨i,_,he.symm⟩
    filter_upwards [ht.eventually_const_lt hl,ht.eventually_lt_const (Int.lt_floor_add_one _)]
      with y hy hy'
    exact Int.floor_eq_iff.mpr ⟨hy.le,hy'⟩
  exact (Filter.eventually_all.mpr each).mono fun _ hy => funext hy

/-- Multiplying a locally continuous family by its vanishing weight
requires no control of the number of branches at a common boundary. -/
private theorem glue {u v : X → ℝ} {L : ℝ} (hu : ContinuousOn u S)
    (hb : ∀ x ∈ S, |v x| ≤ L) (hv : ∀ x ∈ S, u x ≠ 0 → ContinuousWithinAt v S x) :
    ContinuousOn (fun x => u x*v x) S := by
  intro x hx
  by_cases h : u x = 0
  · have h₀ : Tendsto u (𝓝[S] x) (𝓝 0) := by rw [←h]; exact hu x hx
    have h₁ : IsBoundedUnder (· ≤ ·) (𝓝[S] x) (norm ∘ v) := by
      refine ⟨L,?_⟩
      change ∀ᶠ y in 𝓝[S] x, ‖v y‖ ≤ L
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact hb y hy
    show Tendsto (fun y => u y*v y) (𝓝[S] x) (𝓝 (u x*v x))
    rw [h,zero_mul]
    exact h₀.zero_mul_isBoundedUnder_le h₁
  exact (hu x hx).mul (hv x hx h)

def restored (a s : ℝ) (m : I → ℤ) (i : I) := s*((m i:ℝ)+a)

omit [Fintype I] in
theorem restored_error (a : ℝ) {s : ℝ} (hs : 0 < s) (z : I → ℝ) (i : I) :
    |s*z i - restored a s (label a z) i| ≤ s := by
  rw [restored,label,←mul_sub,abs_mul,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans_eq (mul_one _)
  exact abs_le.mpr ⟨by linarith only [Int.floor_le (z i-a)],
    by linarith only [Int.lt_floor_add_one (z i-a)]⟩

variable [Nonempty I]

theorem profile_cap {E : I → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ i, |E i| ≤ B) (i : Fin d) : |profile d E i| ≤ B^(2*d) := by
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun j _ => ?_)
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (h j) _).trans (pow_le_pow_right₀ hB (by omega))

theorem profile_change {E F : I → ℝ} {B r : ℝ}
    (hB : 1 ≤ B) (_hr : 0 ≤ r) (he : ∀ i, |E i| ≤ B) (hf : ∀ i, |F i| ≤ B)
    (h : ∀ i, |E i-F i| ≤ r) (i : Fin d) :
    |profile d E i - profile d F i| ≤ (2*d:ℕ)*B^(2*d)*r := by
  unfold profile
  rw [←expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun j _ => ?_)
  refine (GaloisForLFunctions.RHTower.Matveev.abs_pow_sub_pow_le (he j) (hf j) _).trans ?_
  have hb : 0 ≤ B := zero_le_one.trans hB
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr (by omega))
    (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity))
    (h j) (abs_nonneg _) (by positivity)

def channel (d : ℕ) (a s : ℝ) (z : I → ℝ) :=
  profile d (restored a s (label a z))

theorem channel_continuous {z : X → I → ℝ} {s : X → ℝ} {B : ℝ} (a : ℝ)
    (hz : ContinuousOn z S) (hs : ContinuousOn s S) (hB : 1 ≤ B)
    (hb : ∀ x ∈ S, ∀ i, |restored a (s x) (label a (z x)) i| ≤ B)
    (i : Fin d) : ContinuousOn (fun x => weight a (z x)*channel d a (s x) (z x) i) S := by
  apply glue (weight_continuous a hz) (fun x hx => profile_cap hB (hb x hx) i)
  intro x hx hn
  have hh := label_stable hz hx (mt (weight_zero _ _).mpr hn)
  let f (y : X) := profile d (restored a (s y) (label a (z x))) i
  have hf : ContinuousOn f S := by
    simp only [f,profile,Fintype.expect_eq_sum_div_card,restored]
    exact (continuousOn_finsetSum _ (fun j _ => (hs.mul continuousOn_const).pow _)).div_const _
  refine (hf x hx).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hh] with y hy
    simp only [f,hy]
  · rfl

#print axioms channel_continuous

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Simultaneous interpolation by a dimension deficit

For fixed integer arrays the only real parameters of a mixed
moment record are the weights and the inverse clock readings. The ambient
number of measured moments can exceed that parameter count. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open Finset
open scoped BigOperators
variable {I : Type} [Fintype I] [Nonempty I]
variable {X : Type} [TopologicalSpace X] {S : Set X}

omit [Nonempty I] in
private theorem cap {z : I → ℝ} {s B : ℝ} (h : ∀ i, |s*z i| ≤ B-1) (hs : s ∈ Ioc (0:ℝ) 1)
    (a : ℝ) (i : I) : |restored a s (label a z) i| ≤ B := by
  have hh := restored_error a hs.1 z i
  rw [abs_sub_comm] at hh
  have he : |restored a s (label a z) i| ≤ |restored a s (label a z) i-s*z i| + |s*z i| := by
    simpa only [sub_add_cancel] using abs_add_le (restored a s (label a z) i-s*z i) (s*z i)
  exact he.trans ((add_le_add hh (h i)).trans (by linarith only [hs.2]))

variable {L J : Type} [Fintype L] [Fintype J]

def total (a : L → ℝ) (z : L → I → ℝ) := ∑ l, weight (a l) (z l)

omit [Nonempty I] in
private theorem total_pos {a : L → ℝ} {z : L → I → ℝ}
    (h : ¬∀ l, Hit (a l) (z l)) : 0 < total a z := by
  obtain ⟨l,hl⟩ := not_forall.mp h
  have hh := (weight_nn (a l) (z l)).lt_of_ne (Ne.symm (mt (weight_zero _ _).mp hl))
  exact hh.trans_le (single_le_sum (f:=fun j => weight (a j) (z j))
    (fun _ _ => weight_nn ..) (mem_univ l))

def mix (d : ℕ) (a : L → ℝ) (s : L → ℝ) (z : L → I → ℝ) : Inputs d :=
  fun i => (∑ l, weight (a l) (z l)*channel d (a l) (s l) (z l) i) / total a z

private theorem continuous_mix {z : X → L → I → ℝ} {s : X → L → ℝ} {B : ℝ} (a : L → ℝ)
    (hz : ∀ l, ContinuousOn (fun x => z x l) S) (hs : ∀ l, ContinuousOn (fun x => s x l) S)
    (hB : 1 ≤ B) (hb : ∀ x ∈ S, ∀ l i, |s x l*z x l i| ≤ B-1)
    (hp : ∀ x ∈ S, ∀ l, s x l ∈ Ioc (0:ℝ) 1)
    (ha : ∀ x ∈ S, ¬∀ l, Hit (a l) (z x l)) :
    ContinuousOn (fun x => mix d a (s x) (z x)) S := by
  have ht : ContinuousOn (fun x => total a (z x)) S :=
    continuousOn_finsetSum _ fun l _ => weight_continuous (a l) (hz l)
  apply continuousOn_pi.mpr
  intro i
  have hn : ContinuousOn (fun x => ∑ l, weight (a l) (z x l)*channel d (a l) (s x l) (z x l) i) S :=
    continuousOn_finsetSum _ fun l _ => channel_continuous _ (hz l) (hs l) hB
      (fun x hx => cap (hb x hx l) (hp x hx l) (a l)) i
  exact hn.div ht (fun x hx => (total_pos (ha x hx)).ne')

theorem mix_error {a : L → ℝ} {z : L → I → ℝ} {s : L → ℝ} {B r : ℝ}
    {E : I → ℝ} (hs : ∀ l, s l ∈ Ioc (0:ℝ) 1) (hr : ∀ l, s l ≤ r)
    (hB : 1 ≤ B) (hb : ∀ i, |E i| ≤ B-1) (hE : ∀ l i, s l*z l i=E i)
    (ha : ¬∀ l, Hit (a l) (z l)) (i : Fin d) :
    |mix d a s z i-profile d E i| ≤ (2*d:ℕ)*B^(2*d)*r := by
  have ht := total_pos ha
  let p := profile d E i
  have he (l : L) : |channel d (a l) (s l) (z l) i-p| ≤ (2*d:ℕ)*B^(2*d)*r := by
    rw [abs_sub_comm]
    have h' (k) : |s l*z l k| ≤ B-1 := by rw [hE]; exact hb k
    refine profile_change hB ((hs l).1.le.trans (hr l)) (fun k => (hb k).trans (by linarith))
      (cap h' (hs l) (a l)) ?_ i
    intro k
    rw [←hE l k]
    exact (restored_error _ (hs l).1 _ k).trans (hr l)
  rw [mix,div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  unfold total
  rw [Finset.sum_mul,Finset.mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (weight_nn ..),mul_comm]
  exact mul_le_mul_of_nonneg_right (he l) (weight_nn ..)

def model (d : ℕ) (a : L → ℝ) (c : L → J) (m : L → I → ℤ) (u : L ⊕ J → ℝ) : Inputs d :=
  fun j => ∑ l, u (.inl l) * (u (.inr (c l)))^(2*j.val+1+1) *
    profile d (fun i => (m l i:ℝ)+a l) j

omit [Nonempty I] in
private theorem smooth (a : L → ℝ) (c : L → J) (m : L → I → ℤ) :
    ContDiff ℝ 1 (model d a c m) := by
  apply contDiff_pi.mpr
  intro i
  unfold model
  apply ContDiff.sum
  intro l _
  have ev (j : L ⊕ J) : ContDiff ℝ 1 (fun u : L ⊕ J → ℝ => u j) :=
    contDiff_pi.mp (show ContDiff ℝ 1 (id : (L ⊕ J → ℝ) → L ⊕ J → ℝ) from contDiff_id) j
  exact ((ev (.inl l)).mul ((ev (.inr (c l))).pow _)).mul contDiff_const

omit [Nonempty I] [Fintype J] in
private theorem represent (d : ℕ) (a : L → ℝ) (c : L → J) (s : J → ℝ) (z : L → I → ℝ) :
    ∃ m : L → I → ℤ, ∃ u, model d a c m u = mix d a (s ∘ c) z := by
  refine ⟨fun l => label (a l) (z l),Sum.elim (fun l => weight (a l) (z l)/total a z) s,?_⟩
  funext i
  rw [model,mix,Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  have he : channel d (a l) (s (c l)) (z l) i =
      s (c l)^(2*i.val+1+1)*profile d (fun k => (label (a l) (z l) k:ℝ)+a l) i := by
    simp only [channel,profile,restored,mul_pow,mul_expect]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,he]
  ring

/-- Each phase can be assigned to any clock. A shared clock uses
one real parameter, independently of the number of its targets. -/
theorem simultaneous {z : Inputs d → J → I → ℝ} {s : Inputs d → J → ℝ}
    {E : Inputs d → I → ℝ} {B r : ℝ}
    (a : L → ℝ) (c : L → J) (hp : 0 < ρ) (hq : Fintype.card L + Fintype.card J < d)
    (hz : ∀ j, ContinuousOn (fun x => z x j) (box d ρ))
    (hs : ∀ j, ContinuousOn (fun x => s x j) (box d ρ)) (hB : 1 ≤ B)
    (hb : ∀ x ∈ box d ρ, ∀ i, |E x i| ≤ B-1)
    (hE : ∀ x ∈ box d ρ, ∀ j i, s x j*z x j i=E x i)
    (ht : ∀ x ∈ box d ρ, ∀ j, s x j ∈ Ioc (0:ℝ) 1)
    (hr : ∀ x ∈ box d ρ, ∀ j, s x j ≤ r)
    (F : Inputs d → Inputs d) (hf : ContDiff ℝ 1 F)
    (ha : ∀ x ∈ box d ρ, ∀ y : Inputs d,
      (∀ i, |y i-profile d (E x) i| ≤ (2*d:ℕ)*B^(2*d)*r) →
      ∀ i, |F y i-x i| ≤ ρ/2) :
    ∃ x ∈ box d ρ, ∀ l, Hit (a l) (z x (c l)) := by
  classical
  by_contra h
  have hm (x) (hx : x ∈ box d ρ) : ¬∀ l, Hit (a l) (z x (c l)) := fun he => h ⟨x,hx,he⟩
  have hc := continuous_mix (d:=d) (s:=fun x => s x ∘ c) (z:=fun x => z x ∘ c) a
    (fun l => hz (c l)) (fun l => hs (c l)) hB
    (fun x hx l i => by simp only [Function.comp_apply,hE x hx]; exact hb x hx i)
    (fun x hx l => ht x hx (c l)) hm
  have hk : Fintype.card (L ⊕ J) < d := by rwa [Fintype.card_sum]
  apply obstruction hp hk (hf.continuous.comp_continuousOn hc)
    (fun x hx => ha _ hx _ (mix_error (fun l => ht x hx (c l)) (fun l => hr x hx (c l))
      hB (hb x hx) (fun l => hE x hx (c l)) (hm x hx)))
    (fun m : L → I → ℤ => F ∘ model d a c m) (fun m => hf.comp (smooth a c m))
  intro x _
  obtain ⟨m,u,he⟩ := represent d a c (s x) (z x ∘ c)
  exact ⟨m,u,congrArg F he⟩

#print axioms simultaneous

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
