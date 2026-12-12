import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Gap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.PhysicalWindow

/-! # Radial control and opposite readings

Along a segment the smoothed date cannot advance by four
within one step. Such a move would give two fits separated by
a forbidden lag between two and six. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
variable {T R ρ : ℝ}

/-- An intermediate-value argument in each short subinterval.
The bound is only needed while the clock remains in the band. -/
theorem advance {m : ℕ} (hm : 0 < m) {v g : ℝ → ℝ}
    (hg : Continuous g) (hv : v 0=T)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, |v t-g t| ≤ 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc s 1, (m:ℝ)*(t-s) ≤ 1 →
      |v s-T| ≤ 4*m+2 → 2 ≤ |v t-v s| → |v t-v s| ≤ 6 → False) :
    |v 1-T| ≤ 4*m+2 := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₀ := he 0 ⟨le_rfl,zero_le_one⟩
  rw [hv,abs_sub_comm] at h₀
  have aux (j : ℕ) (hj : j ≤ m) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
      (hjs : (m:ℝ)*s ≤ j) : |g s-T| ≤ 4*j+1 := by
    induction j generalizing s with
    | zero =>
      rw [Nat.cast_zero,mul_zero,zero_add]
      rw [Nat.cast_zero] at hjs
      have he' : s=0 := (le_of_mul_le_mul_left (hjs.trans_eq (mul_zero (m:ℝ)).symm) hm').antisymm hs.1
      rwa [he']
    | succ j ih =>
      rw [Nat.cast_succ] at hjs ⊢
      let a := max 0 (s-1/(m:ℝ))
      have hal : 0 ≤ a := le_max_left ..
      have has' : a ≤ s := max_le hs.1 (sub_le_self _ (by positivity))
      have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨hal,has'.trans hs.2⟩
      have hma : (m:ℝ)*a ≤ j := by
        rcases max_choice (0:ℝ) (s-1/(m:ℝ)) with hz|hz
        · rw [show a=0 from hz,mul_zero];positivity
        rw [show a=_ from hz,mul_sub,mul_one_div,div_self hm'.ne']
        linarith only [hjs]
      have hstep : (m:ℝ)*(s-a) ≤ 1 := by
        rw [mul_comm,←le_div_iff₀ hm']
        exact sub_le_comm.mp (show s-1/(m:ℝ) ≤ a from le_max_right ..)
      have hprev := ih (by omega) a ha hma
      have ha' := he a ha
      have hsmall : |v a-T| ≤ 4*m+2 := by
        have hj' : (j:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
        linarith only [abs_sub_le (v a) (g a) T,ha',hprev,hj']
      have hfour : |g s-g a| < 4 := by
        by_contra! hbig
        obtain ⟨t,ht,hg'⟩ := intermediate_value_Icc has'
          (hg.sub continuous_const).abs.continuousOn
          (show (4:ℝ) ∈ Set.Icc |g a-g a| |g s-g a| from ⟨by norm_num,hbig⟩)
        change |g t-g a|=4 at hg'
        have ht₁ := ht.2.trans hs.2
        have ht' := he t ⟨hal.trans ht.1,ht₁⟩
        apply h a ha t ⟨ht.1,ht₁⟩ ((mul_le_mul_of_nonneg_left
          (sub_le_sub_right ht.2 _) hm'.le).trans hstep) hsmall
        · linarith only [abs_sub_le (g t) (v t) (g a),abs_sub_le (v t) (v a) (g a),
            abs_sub_comm (g t) (v t),hg',ha',ht']
        linarith only [abs_sub_le (v t) (g t) (v a),abs_sub_le (g t) (g a) (v a),
          abs_sub_comm (g a) (v a),hg',ha',ht']
      linarith only [abs_sub_le (g s) (g a) T,hfour,hprev]
  have hh := aux m le_rfl 1 ⟨zero_le_one,le_rfl⟩ (mul_one _).le
  linarith only [hh,he 1 ⟨zero_le_one,le_rfl⟩,abs_sub_le (v 1) (g 1) T]

/-- A finite chain of arcs ending at the negative of its start
contains a zero of every odd continuous real test. -/
theorem balanced {N : ℕ} {u : Fin (K+1) → ℝ → Inputs N}
    (hc : ∀ i, Continuous (u i))
    (hj : ∀ i j : Fin (K+1), i.val+1=j.val → u i 1=u j 0)
    (hend : u (Fin.last K) 1= -u 0 0) {g : Inputs N → ℝ} (hg : Continuous g) :
    ∃ i t, t ∈ Set.Icc (0:ℝ) 1 ∧ g (u i t)=g (-u i t) := by
  let f i t := g (u i t)-g (-u i t)
  have h (i) : Continuous (f i) := (hg.comp (hc i)).sub (hg.comp (hc i).neg)
  by_contra! hn
  have hz (i) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : f i t ≠ 0 := sub_ne_zero.mpr (hn i t ht)
  have edge (i) : 0 < f i 0 ↔ 0 < f i 1 := by
    constructor
    · intro hp
      by_contra! hq
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one (h i).continuousOn
        (show 0 ∈ Set.Icc (f i 1) (f i 0) from ⟨hq,hp.le⟩)
      exact hz i t ht he
    intro hp
    by_contra! hq
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one (h i).continuousOn
      (show 0 ∈ Set.Icc (f i 0) (f i 1) from ⟨hq,hp.le⟩)
    exact hz i t ht he
  have chain (j : ℕ) (hj' : j < K+1) : 0 < f 0 0 ↔ 0 < f ⟨j,hj'⟩ 1 := by
    induction j with
    | zero => exact edge 0
    | succ j ih =>
      have ha : j < K+1 := by omega
      have he : f ⟨j,ha⟩ 1=f ⟨j+1,hj'⟩ 0 := by
        unfold f;rw [hj _ ⟨j+1,hj'⟩ rfl]
      apply (ih ha).trans
      rw [he];exact edge _
  have hlast : 0 < f 0 0 ↔ 0 < f (Fin.last K) 1 := chain K (by omega)
  have hneg : f (Fin.last K) 1= -f 0 0 := by unfold f;rw [hend,neg_neg,neg_sub]
  rw [hneg] at hlast
  rcases lt_or_gt_of_ne (hz 0 0 ⟨le_rfl,zero_le_one⟩) with hlt|hgt
  · exact hlt.not_ge (hlast.mpr (neg_pos.mpr hlt)).le
  exact hgt.not_ge (neg_pos.mp (hlast.mp hgt)).le

#print axioms advance
#print axioms balanced

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## Transport by a short lag

A small change of fields costs the absolute date only once.
After subtraction the price of returning to the central field
is proportional to the lag. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
variable {T R ρ : ℝ}
open PrescribedTimes PrecisionReturns ReturnExcursions.Iterated
open LocalPatches LocalPatches.PhysicalSpeed
variable {x : Coeff n} {v g : Inputs (n+2) → ℝ}

def field (x : Coeff n) (u : Inputs (n+2)) := displaced (full n) x u
def warm (x : Coeff n) (u : Inputs (n+2)) (a : ℝ) := Fit (field x u) (budget (n+2)) a

def Fence (x : Coeff n) (R : ℝ) :=
  ∀ h : ℝ, 1 ≤ |h| → |h| ≤ R →
    ¬ HasProjectiveCircuitApproximation (n+2) (1/4) (budget (n+2)+budget (n+2))
      (unitaryEvolution (generator x).val h)

theorem field_zero (x : Coeff n) : field x 0=x := by
  funext l
  simp [field,displaced]

theorem field_add (x : Coeff n) (u w : Inputs (n+2)) :
    field (field x u) w = field x (u+w) := by
  funext l
  simp only [field,displaced,Pi.add_apply,add_assoc]
  congr 1
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem step_cost {u w : Inputs (n+2)} (hu : w-u ∈ box (n+2) ρ) :
    ‖(generator (field x w)).val-(generator (field x u)).val‖ ≤ (n+2:ℕ)*ρ := by
  have h := movement (full n) (field x u) hu
  rw [norm_sub_rev]
  change ‖(generator (field x u)).val-(generator (field (field x u) (w-u))).val‖ ≤ _ at h
  rwa [field_add,show u+(w-u)=w by abel] at h

private theorem separate (hf : Fence x R) (hr : R*((n+2:ℕ)*ρ) ≤ 1/25)
    {u w : Inputs (n+2)} {a b : ℝ} (hw : w ∈ box (n+2) ρ)
    (hu' : |a| *‖(generator (field x w)).val-(generator (field x u)).val‖ ≤ 11/100-1/10)
    (ha : warm x u a) (hb : warm x w b) (hl : 1 ≤ |b-a|) (hh : |b-a| ≤ R) : False := by
  let G := generator (field x w)
  have h₁ : HasProjectiveCircuitApproximation (n+2) (11/100) (budget (n+2))
      (unitaryEvolution G.val a) := transfer hu' ha
  have h₂ := affordable_add_time G (x:= -a) (y:=b) (h₁.neg_time G) hb
  rw [show -a+b=b-a by ring] at h₂
  apply hf _ hl hh
  apply transfer (x:=field x w) _ h₂
  exact (mul_le_mul hh (movement (full n) x hw) (norm_nonneg _)
    ((abs_nonneg _).trans hh)).trans (hr.trans (by norm_num))

theorem smooth (hf : Fence x R) (hr : R*((n+2:ℕ)*ρ) ≤ 1/25)
    (hv : ∀ u ∈ box (n+2) ρ, warm x u (v u))
    (hj : ¬Jump (box (n+2) ρ) v R) :
    ∃ g : Inputs (n+2) → ℝ, Continuous g ∧ ∀ u ∈ box (n+2) ρ, |v u-g u| ≤ 1 := by
  apply smooth_selection (closed_box ..)
  intro u hu
  let H (w : Inputs (n+2)) := (generator (field x w)).val
  have hc : Continuous H := (LevelCurves.field_continuous n).comp (continuous_displaced (full n) x)
  have h₀ : ∀ᶠ w in 𝓝 u, |v u| * ‖H w-H u‖ < 11/100-1/10 :=
    (continuous_const.mul (hc.sub continuous_const).norm).continuousAt.eventually
      (gt_mem_nhds (show |v u| * ‖H u-H u‖ < 11/100-1/10 by norm_num))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h₀,eventually_nhdsWithin_iff.mp (not_frequently.mp fun hh => hj ⟨u,hu,hh⟩)]
    with w hw h
  intro hm
  exact le_of_not_gt fun ha => separate hf hr hm hw.le (hv u hu) (hv w hm)
    ha.le (le_of_not_gt (h hm))

def steps (K : ℕ) : ℕ := 2^(390010*K)

theorem step_price (hk : 1 ≤ K) :
    200*(K:ℝ)*Orbit.horizon K ≤ steps K := by
  unfold Orbit.horizon steps
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (200:ℝ) ≤ 2^8)
    (show (K:ℝ) ≤ 2^K by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
    (by positivity)) (by positivity : (0:ℝ) ≤ 2^(390000*K))).trans
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem band_room (hk : 1 ≤ K) (hT : late K ≤ T) : 4*(steps K:ℝ)+2 ≤ T/100 := by
  have hp : 1 ≤ (steps K:ℝ) := Nat.one_le_cast.mpr (by unfold steps; positivity)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  apply le_trans _ hT
  apply le_trans (b:=(2:ℝ)^10*steps K) (by linarith only [hp])
  unfold steps late
  push_cast
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem scale_inside {W : ℝ} (hT : 0 < T) (hρ : W / T ≤ ρ)
    {u : Inputs K} (hu : u ∈ box K W) : T⁻¹ • u ∈ box K ρ := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hT)]
  exact (mul_le_mul_of_nonneg_left (hu j) (inv_pos.mpr hT).le).trans
    (by rw [inv_mul_eq_div];exact hρ)

theorem segment {u : Inputs K} (hu : u ∈ box K ρ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    s • u ∈ box K ρ := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hu j)

private theorem step_transport {W : ℝ} {m : ℕ} {z : Inputs (n+2)} (hz : z ∈ box (n+2) (W/T))
    (h₀ : 0 < T) (hc : 200*((n+2:ℕ):ℝ)*W ≤ m) {s t a : ℝ} (hst : s ≤ t)
    (hstep : (m:ℝ)*(t-s) ≤ 1) (ha : band T a) :
    |a| *‖(generator (field x (t • z))).val-(generator (field x (s • z))).val‖ ≤ 11/100-1/10 := by
  have hs : 0 ≤ t-s := sub_nonneg.mpr hst
  have hb : t • z-s • z ∈ box (n+2) ((t-s)*(W/T)) := by
    rw [←sub_smul]
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hz i) hs
  have h₁ : |a| ≤ 2*T := by
    rw [abs_of_pos ((half_pos h₀).trans_le (band_bounds ha).1)]
    exact (band_bounds ha).2
  refine (mul_le_mul h₁ (step_cost (x:=x) hb) (norm_nonneg _) (by positivity)).trans ?_
  have hr := (mul_le_mul_of_nonneg_right hc hs).trans hstep
  field_simp
  <;> linarith only [hr]

/-- A transfer between two nearby fields only needs the absolute
clock over one short step. This works at any displacement scale. -/
theorem stay {W : ℝ} {m : ℕ} (hf : Fence x R) (hR : 6 ≤ R) (hr : R*((n+2:ℕ)*ρ) ≤ 1/25)
    (hT : 0 < T) (hρ : W / T ≤ ρ) (hm : 0 < m)
    (hc : 200*((n+2:ℕ):ℝ)*W ≤ m) (ha : 4*(m:ℝ)+2 ≤ T/100)
    (hv : ∀ u ∈ box (n+2) ρ, warm x u (v u)) (h₀ : v 0=T)
    (hg : Continuous g) (he : ∀ u ∈ box (n+2) ρ, |v u-g u| ≤ 1)
    {u : Inputs (n+2)} (hu : u ∈ box (n+2) W) :
    band T (v (T⁻¹ • u)) := by
  let z := T⁻¹ • u
  have hz := scale_inside hT hρ hu
  have hh : |v ((1:ℝ) • z)-T| ≤ 4*(m:ℝ)+2 := by
    refine advance hm
      (v:=fun s => v (s • z)) (g:=fun s => g (s • z))
      (hg.comp (continuous_id.smul continuous_const)) (by rw [zero_smul,h₀])
      (fun s hs => he _ (segment hz hs)) ?_
    intro s hs t ht hst hb hl hh
    have ht' := segment hz (show t ∈ Set.Icc (0:ℝ) 1 from ⟨hs.1.trans ht.1,ht.2⟩)
    exact separate hf hr ht' (step_transport (scale_inside hT le_rfl hu) hT hc ht.1 hst
      (show band T (v (s • z)) from hb.trans ha)) (hv _ (segment hz hs)) (hv _ ht')
      ((by norm_num : (1:ℝ) ≤ 2).trans hl) (hh.trans hR)
  rw [one_smul] at hh
  exact hh.trans ha

theorem half_large (hk : 2 ≤ K) : 2 ≤ half K := by
  unfold half Orbit.width
  push_cast
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (by norm_num : (2:ℝ)*2 ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Every selection of visits with a sufficiently late central date
has large local oscillation. There is no bound on its other dates. -/
theorem jumps {F : Finset ℂ} (hF : hasNet F) (hk : 4096+128*F.card ≤ n+2)
    (hvar : ∀ y : Coeff n, rise variation x y ≤ rate n*mass y^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hp : Orbit.prepared n x)
    (hf : Fence x R) (hR : 6 ≤ R) (hr : R*((n+2:ℕ)*ρ) ≤ 1/25)
    (hv : ∀ u ∈ box (n+2) ρ, warm x u (v u))
    (hT : late (n+2) ≤ v 0) (hρ : Orbit.horizon (n+2) / v 0 ≤ ρ) :
    Jump (box (n+2) ρ) v R := by
  by_contra h
  obtain ⟨g,hg,he⟩ := smooth hf hr hv h
  obtain ⟨u,hc,hu,hj,hl,hp'⟩ := path hF hk hvar hx hp hT
  let G (z : Inputs (n+2)) := g ((v 0)⁻¹ • z)
  have hG : Continuous G := hg.comp (continuous_const.smul continuous_id)
  obtain ⟨i,t,ht,hs⟩ := balanced hc hj hl hG
  have hu₁ := hu i t ht
  have hu₂ := opposite hu₁
  have hb := fun z hz => stay hf hR hr (m:=steps (n+2)) (late_pos hT) hρ
    (by unfold steps;positivity) (step_price (by omega)) (band_room (by omega) hT)
    hv rfl hg he (u:=z) hz
  have h₁ := scale_inside (late_pos hT) hρ hu₁
  have h₂ := scale_inside (late_pos hT) hρ hu₂
  have hd := hp' i t ht _ _ (hb _ hu₁) (hb _ hu₂) (hv _ h₁) (hv _ h₂)
  apply hd.not_ge
  apply le_trans _ (half_large (by omega))
  have hh := he _ h₁
  unfold G at hs
  rw [hs] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add hh ((abs_sub_comm ..).le.trans
    (he _ h₂))).trans (by norm_num))

#print axioms smooth
#print axioms stay
#print axioms jumps
#print axioms band_room

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## First visits with the crossing recomputed

The crossing and the later closed fit persist in every finite
cluster limit. The least dates at the central field therefore
give lower bounds even when a selected branch ends. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
variable {T R ρ : ℝ}
open PrescribedTimes PrecisionReturns ReturnExcursions.Iterated
open LocalPatches LocalPatches.PhysicalSpeed
variable {x : Coeff n} {v g : Inputs (n+2) → ℝ}
variable {D : Set (Inputs (n+2))} {u : Inputs (n+2)} {a t : ℝ} {s : ℕ}

def start (a : ℝ) (x : Coeff n) := max a (original x)
def visit (a : ℝ) (s : ℕ) (x : Coeff n) :=
  firstVisit (generator x) (start a x) s (1/10)

theorem visit_least (a : ℝ) (s : ℕ) (x : Coeff n) :
    IsLeast {t | start a x ≤ t ∧ Fit x s t} (visit a s x) :=
  firstVisit_isLeast _ _ _ (by norm_num)

theorem original_date (hx : Genuine x) (s : ℕ) :
    visit 0 s x = visited s x := by
  rw [visit,start,max_eq_right hx.1.1]
  rfl

private theorem distance_limit (s : ℕ) {p : ℕ → Inputs (n+2)} {b : ℕ → ℝ}
    (hu : Tendsto p atTop (𝓝 u)) (ht : Tendsto b atTop (𝓝 t)) :
    Tendsto (fun i => orbitCircuitDistance (generator (field x (p i))) s (b i)) atTop
      (𝓝 (orbitCircuitDistance (generator (field x u)) s t)) := by
  have h := (((LevelCurves.field_continuous n).comp (continuous_displaced (full n) x)).tendsto u
    |>.comp hu).prodMk_nhds ht
  exact ((Metric.continuous_infDist_pt (phaseCircuitMatrixImageAtMost (n+2) s)).tendsto _).comp
    ((continuous_unitaryEvolution.tendsto _).comp h)

theorem cluster_fit (hc : Cluster D v u t)
    (h : ∀ y ∈ D, Fit (field x y) s (v y)) : Fit (field x u) s t := by
  obtain ⟨p,hp,ht,hv⟩ := hc
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
  apply le_of_tendsto (distance_limit (x:=x) s ht hv)
  exact Eventually.of_forall fun i => (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    (h (p i) (hp i))

theorem cluster_lower (hc : Cluster D v 0 t) (hx : Genuine x)
    (h : ∀ y ∈ D, Genuine (field x y) ∧ start a (field x y) ≤ v y ∧ Fit (field x y) s (v y)) :
    visit a s x ≤ t := by
  have hit := cluster_fit hc (fun y hy => (h y hy).2.2)
  rw [field_zero] at hit
  apply (visit_least ..).2
  refine ⟨max_le ?_ ?_,hit⟩
  · obtain ⟨p,hp,_,hv⟩ := hc
    exact ge_of_tendsto hv (Eventually.of_forall fun i =>
      (le_max_left ..).trans (h _ (hp i)).2.1)
  obtain ⟨p,hp,hu,hv⟩ := hc
  let b (i : ℕ) := original (field x (p i))
  have hle (i) : b i ≤ v (p i) := (le_max_right ..).trans (h _ (hp i)).2.1
  have hb : ∀ᶠ i in atTop, b i ∈ Set.Icc 0 (t+1) := by
    filter_upwards [hv.eventually_le_const (lt_add_one t)] with i hi
    exact ⟨(h _ (hp i)).1.1.1,(hle i).trans hi⟩
  obtain ⟨q,hq,j,hj,hl⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hm := distance_limit (x:=x) (nearHilbertContinuousCircuitBudget (n+2))
    (hu.comp hj.tendsto_atTop) hl
  rw [field_zero] at hm
  have he : 9/80 ≤ orbitCircuitDistance (generator x) (nearHilbertContinuousCircuitBudget (n+2)) q :=
    ge_of_tendsto hm (Eventually.of_forall fun i => (h _ (hp (j i))).1.1.2)
  exact (hx.2 (show q ∈ _ from ⟨hq.1,he⟩)).trans
    (le_of_tendsto_of_tendsto hl (hv.comp hj.tendsto_atTop)
      (Eventually.of_forall fun i => hle (j i)))

def patch (x : Coeff n) (D : Set (Inputs (n+2))) :=
  {u | u ∈ D ∧ MaximallyProjectiveEnergy (energies (field x u)) ∧ Genuine (field x u)}

theorem dense_patch (he : Entropy (n+2)) (hp : MaximallyProjectiveEnergy (energies x))
    (hd : ∀ᵐ u ∂volume, u ∈ D) : Dense (patch x D) := by
  apply Measure.dense_of_ae (μ:=volume)
  filter_upwards [hd,full_slice hp (full n)] with u hu hu'
  exact ⟨hu,hu',genuine he hu'⟩

def scale (K : ℕ) (t : ℝ) := Orbit.horizon K/t

theorem scale_price (hk : 1 ≤ K) (hT : late K ≤ T) (hr : R ≤ (K:ℝ)^2) :
    R*((K:ℝ)*scale K T) ≤ 1/25 := by
  have hp := late_pos hT
  have hf := Orbit.horizon_pos K
  apply (mul_le_mul_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg hf.le hp.le))).trans
  rw [scale,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hp (by norm_num),one_mul]
  apply le_trans _ hT
  rw [←mul_assoc,←pow_succ]
  have hm : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3) hf.le)
    (by norm_num : (25:ℝ) ≤ 2^5) (by norm_num) (by positivity)).trans
  unfold Orbit.horizon late
  rw [←pow_mul,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def Oscillates (x : Coeff n) (R : ℝ) :=
  ∀ (D : Set (Inputs (n+2))), (∀ᵐ u ∂volume, u ∈ D) → ∀ (s : ℕ), s ≤ budget (n+2) →
    ∀ a : ℝ, late (n+2) ≤ visit a s x →
      PairJump (box (n+2) (scale (n+2) (visit a s x))) (patch x D)
        (fun u => visit a s (field x u)) R

theorem oscillates {F : Finset ℂ} (hF : hasNet F) (hk : 4096+128*F.card ≤ n+2)
    (hvar : ∀ y : Coeff n, rise variation x y ≤ rate n*mass y^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hp : Orbit.prepared n x)
    (hf : Fence x R) (hR : 6 ≤ R) (hr : R ≤ ((n+2:ℕ):ℝ)^2)
    (he : Entropy (n+2)) (hm : MaximallyProjectiveEnergy (energies x)) :
    Oscillates x R := by
  intro D hd s hs a hT
  have hgen := genuine he hm
  let ρ := scale (n+2) (visit a s x)
  have hn : 0 < ρ := div_pos (Orbit.horizon_pos _) (late_pos hT)
  have hz : (0 : Inputs (n+2)) ∈ box (n+2) ρ := fun _ => by simpa using hn.le
  apply of_cluster (dense_patch he hm hd)
  intro w hw
  have hl := cluster_lower (hw 0 hz) hgen (a:=a) (s:=s) fun y hy =>
    ⟨hy.2.2,(visit_least ..).1⟩
  apply jumps hF hk hvar hx hp hf hR (scale_price (by omega) hT hr) _ (hT.trans hl)
    (div_le_div_of_nonneg_left (Orbit.horizon_pos _).le (late_pos hT) hl)
  intro u hu
  obtain ⟨z,hz',C,hC,h⟩ := cluster_fit (s:=s) (x:=x) (hw u hu)
    (fun y _ => (visit_least a s (field x y)).1.2)
  exact ⟨z,hz',C,hC.trans hs,h⟩

#print axioms cluster_lower
#print axioms oscillates

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## Essential oscillation of positive-budget first-visit dates

A sufficiently late central visit forces large jumps inside a
field cube inversely proportional to that visit. In particular
the conclusion applies unconditionally when observation starts
at the later of the crossing and the exponential threshold. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
variable {T R ρ : ℝ}
open PrescribedTimes PrecisionReturns ReturnExcursions.Iterated
open LocalPatches LocalPatches.PhysicalSpeed
variable {x : Coeff n} {v g : Inputs (n+2) → ℝ}
variable {D : Set (Inputs (n+2))} {u : Inputs (n+2)} {a t : ℝ} {s : ℕ}
open BlockDilations.AdaptiveCuts
open private aggregateSeamHorizon_le_sq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon

private theorem small {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ((budget K+budget K:ℕ):ℝ) ≤ τ*K := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/τ)
  filter_upwards [eventually_ge_atTop (2^m)] with K hk
  have hl := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk
  have h : m*budget K ≤ K :=
    (Nat.mul_le_mul_right _ (show m ≤ 4096*(Nat.log 2 K+1) by omega)).trans (Nat.mul_div_le ..)
  have h' : (m:ℝ)*(budget K:ℝ) ≤ K := by exact_mod_cast h
  have hm' : 2 ≤ τ*m := (div_lt_iff₀' hτ).mp hm |>.le
  rw [Nat.cast_add,←two_mul]
  exact (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h' hτ.le)

def horizon (δ k : ℝ) := max 6 (δ*aggregateSeamHorizon k)

theorem gaussian_fence :
    ∃ δ > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := ((k+3:ℕ):ℝ)
      Fence (draw (k+1) ω) (horizon δ K) ∧ horizon δ K ≤ K^2 := by
  obtain ⟨τ,hτ,A,_,δ,hδ,hfloor⟩ := gaussian_aggregate_gate_floor
  obtain ⟨c,hc,hinit⟩ := RepeatedGates.PhysicalBlocks.gaussian_strict_spanning_floor
    (a:=1) (T:=6) (by norm_num)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  have h₁ := tendsto_add_atTop_nat 1
  have h₃ := tendsto_add_atTop_nat 3
  have hK : Tendsto (fun k : ℕ => ((k+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h₃
  filter_upwards [hfloor,hinit] with ω hf hi
  filter_upwards [h₁.eventually hf,h₁.eventually hi,hK.eventually (eventually_ge_atTop A),
    h₃.eventually (aggregateSeamHorizon_le_sq (min_le_right δ 1)),
    h₃.eventually (small hτ),h₃.eventually (small (by norm_num : (0:ℝ) < 1/2))]
    with k ha hb hc' hd he hg
  let K := ((k+3:ℕ):ℝ)
  have hn : 3 ≤ K := by unfold K;exact_mod_cast (show 3 ≤ k+3 by omega)
  have hn' : 1 ≤ K := by linarith only [hn]
  refine ⟨?_,max_le (by nlinarith only [hn]) hd⟩
  intro t ht h f
  rcases le_max_iff.mp h with h₆|h'
  · have hu := hb t ⟨ht,h₆⟩ _ f
    apply hu.not_ge
    have h' : 1/2*K ≤ ((k+1+1:ℕ):ℝ) := by unfold K;push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) k]
    exact hg.trans (h'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hc])))
  have hH : 0 ≤ aggregateSeamHorizon K :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans hn') _)
      (Real.rpow_nonneg (Real.log_nonneg hn') _)
  exact (ha t (hc'.trans (le_mul_of_one_le_right (zero_le_one.trans hn') ht))
    (h'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hH)) _ f).not_ge he

theorem gaussian_jumps :
    ∃ δ > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Genuine (draw (k+1) ω) ∧ Oscillates (draw (k+1) ω) (horizon δ ((k+3:ℕ):ℝ)) := by
  obtain ⟨δ,hδ,hf⟩ := gaussian_fence
  obtain ⟨F,_,hF⟩ := scalar_net
  have h₁ := tendsto_add_atTop_nat 1
  have h₃ := tendsto_add_atTop_nat 3
  have ht := prefix_exclusion (fun k => {x | ¬Orbit.prepared (k+1) x}) _ Orbit.section_price
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hf,gaussian_spread,Retimed.light,ht,
    gaussian_path_all_prefixes_maximally_projective] with ω hw hs hl hp hm
  filter_upwards [hw,h₁.eventually hs,hl,hp,eventually_ge_atTop (4096+128*F.card),
    h₃.eventually eventually_nearHilbertContinuousCircuitEntropy_lt_projectiveBooleanCarrier]
    with k hh hr hx hpre hk he
  exact ⟨genuine he (hm k),oscillates hF (by omega) hr hx (not_not.mp hpre) hh.1
    (le_max_left ..) hh.2 he (hm k)⟩

/-- For the original first visit the threshold need only hold
at the central field. At all displaced fields use their own crossing. -/
theorem Oscillates.original (h : Oscillates x R) (hgen : Genuine x)
    (hd : ∀ᵐ u ∂volume, u ∈ D) (hs : s ≤ budget (n+2)) :
    visited s x < late (n+2) ∨
      PairJump (box (n+2) (scale (n+2) (visited s x))) (patch x D)
        (fun u => visited s (field x u)) R := by
  rcases lt_or_ge (visited s x) (late (n+2)) with ht|ht
  · exact Or.inl ht
  right
  have hh := h D hd s hs 0 (by rwa [original_date hgen])
  rw [original_date hgen] at hh
  obtain ⟨z,hz,h⟩ := hh
  refine ⟨z,hz,fun U hu => ?_⟩
  obtain ⟨p,hp,q,hq,hl⟩ := h U hu
  rw [original_date hp.2.2.2,original_date hq.2.2.2] at hl
  exact ⟨p,hp,q,hq,hl⟩

theorem Oscillates.after (h : Oscillates x R) (hd : ∀ᵐ u ∂volume, u ∈ D)
    (hs : s ≤ budget (n+2)) (ha : late (n+2) ≤ a) :
    PairJump (box (n+2) (scale (n+2) (visit a s x))) (patch x D)
      (fun u => visit a s (field x u)) R :=
  h D hd s hs a (ha.trans ((le_max_left ..).trans (visit_least ..).1.1))

#print axioms gaussian_fence
#print axioms gaussian_jumps
#print axioms Oscillates.original
#print axioms Oscillates.after

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
