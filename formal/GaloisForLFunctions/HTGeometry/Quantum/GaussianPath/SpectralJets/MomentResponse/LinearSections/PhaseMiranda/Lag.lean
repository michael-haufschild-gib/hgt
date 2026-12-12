import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Index
import Mathlib.Analysis.Convex.PartitionOfUnity
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Interpolation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich

/-! # Smoothing a clock with small local oscillation

Local clusters need no regularity or measurability. A finite family
of continuous clocks then covers every prescribed reading to within
one mesh step. -/

open _root_.Matrix Finset
open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}

def Jump (s : Set (Inputs d)) (v : Inputs d → ℝ) (R : ℝ) :=
  ∃ u ∈ s, ∃ᶠ w in 𝓝[s] u, R < |v w-v u|

theorem closed_box (d : ℕ) (ρ : ℝ) : IsClosed (box d ρ) := by
  rw [show box d ρ = ⋂ j : Fin d, {u : Inputs d | |u j| ≤ ρ} by
    ext u; simp [box]]
  exact isClosed_iInter fun j => isClosed_le (continuous_apply j).abs continuous_const

theorem smooth_selection {s : Set (Inputs d)} (hs : IsClosed s)
    {v : Inputs d → ℝ} {r : ℝ}
    (h : ∀ u ∈ s, ∀ᶠ w in 𝓝[s] u, |v w-v u| ≤ r) :
    ∃ g : Inputs d → ℝ, Continuous g ∧ ∀ u ∈ s, |v u-g u| ≤ r := by
  classical
  let t (u : Inputs d) := if u ∈ s then Icc (v u-r) (v u+r) else Set.univ
  have ht (u : Inputs d) : Convex ℝ (t u) := by
    unfold t
    split
    · exact convex_Icc _ _
    · exact convex_univ
  have hc (u : Inputs d) : ∃ c, ∀ᶠ w in 𝓝 u, c ∈ t w := by
    refine ⟨v u,?_⟩
    by_cases hu : u ∈ s
    · filter_upwards [eventually_nhdsWithin_iff.mp (h u hu)] with w hw
      unfold t
      split
      · rename_i hm
        obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (hw hm)
        exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
      · exact Set.mem_univ _
    filter_upwards [hs.compl_mem_nhds hu] with w hw
    unfold t
    rw [if_neg hw]
    exact Set.mem_univ _
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hc
  refine ⟨g,g.continuous,fun u hu => ?_⟩
  have hh := hg u
  unfold t at hh
  rw [if_pos hu,Set.mem_Icc] at hh
  exact abs_sub_le_iff.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

def mesh (A C : ℝ) := ⌈(2*A)*(100*C)⌉₊+1
def offset (A C K : ℝ) (p : Fin (mesh A C)) :=
  ((p.val:ℝ)/(100*C)-A)/K

variable {A C K : ℝ}

theorem offset_lower (hC : 0 < C) (hK : 0 < K) (p : Fin (mesh A C)) :
    -(A/K) ≤ offset A C K p := by
  rw [← neg_div,offset]
  rw [sub_eq_add_neg]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hK.le

theorem near_mesh (hC : 0 < C) (hK : 0 < K) {v g : ℝ} (h : |v-g| ≤ A/K) :
    ∃ p : Fin (mesh A C), |v-(g+offset A C K p)| ≤ 1/(100*C*K) := by
  have h' := abs_le.mp h
  let y := ((v-g)*K+A)*(100*C)
  have h₀ : 0 ≤ y := mul_nonneg (by
    have hl := (div_le_iff₀ hK).mp (show -A/K ≤ v-g by rw [neg_div];exact h'.1)
    linarith only [hl]) (by positivity)
  have h₁ : y ≤ 2*A*(100*C) := mul_le_mul_of_nonneg_right (by
    linarith only [(le_div_iff₀ hK).mp h'.2]) (by positivity)
  have h₂ : ⌊y⌋₊ < mesh A C := by
    rw [mesh,Nat.lt_succ_iff]
    exact Nat.cast_le.mp ((Nat.floor_le h₀).trans (h₁.trans (Nat.le_ceil _)))
  let p : Fin (mesh A C) := ⟨_,h₂⟩
  refine ⟨p,?_⟩
  have he : (v-(g+offset A C K p))*(100*C*K) = y-↑⌊y⌋₊ := by
    simp only [offset,p,y]
    field_simp
    ring
  have hs : 0 < 100*C*K := by positivity
  rw [le_div_iff₀ hs,← abs_of_pos hs,← abs_mul,he]
  exact abs_le.mpr ⟨by linarith only [Nat.floor_le h₀],
    by linarith only [Nat.lt_floor_add_one y]⟩

#print axioms smooth_selection
#print axioms near_mesh


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Oscillation on a dense set of genuine observations

If observed dates have small local diameter, their graph has
a finite cluster value at every center. Any choice of such
values inherits the same local oscillation bound. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}

variable {S B : Set (Inputs d)} {v : Inputs d → ℝ} {R : ℝ}

def PairJump (B S : Set (Inputs d)) (v : Inputs d → ℝ) (R : ℝ) :=
  ∃ x ∈ B, ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ S, ∃ z ∈ U ∩ S, R < |v z-v y|

def Cluster (S : Set (Inputs d)) (v : Inputs d → ℝ) (x : Inputs d) (a : ℝ) :=
  ∃ f : ℕ → Inputs d, (∀ i, f i ∈ S) ∧ Tendsto f atTop (𝓝 x) ∧
    Tendsto (fun i => v (f i)) atTop (𝓝 a)

private theorem has_cluster (hS : Dense S) {x : Inputs d} {U : Set (Inputs d)} (hu : U ∈ 𝓝 x)
    (h : ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, |v z-v y| ≤ R) :
    ∃ a, Cluster S v x a := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (hS x)
  have he : ∀ᶠ i in atTop, f i ∈ U ∩ S := (ht.eventually hu).mono fun i hi => ⟨hi,hf i⟩
  obtain ⟨m,hm⟩ := he.exists
  have hv : ∀ᶠ i in atTop, v (f i) ∈ Icc (v (f m)-R) (v (f m)+R) := by
    filter_upwards [he] with i hi
    obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (h _ hm _ hi)
    exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
  obtain ⟨a,_,g,hg,ha⟩ := isCompact_Icc.tendsto_subseq' hv.frequently
  exact ⟨a,f ∘ g,fun i => hf _,ht.comp hg.tendsto_atTop,ha⟩

theorem Cluster.bound {x y : Inputs d} {a b : ℝ}
    (hx : Cluster S v x a) (hy : Cluster S v y b)
    {U : Set (Inputs d)} (hu : U ∈ 𝓝 x) (hu' : U ∈ 𝓝 y)
    (h : ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, |v z-v y| ≤ R) : |b-a| ≤ R := by
  obtain ⟨p,hp,ht,hv⟩ := hx
  obtain ⟨q,hq,ht',hv'⟩ := hy
  apply le_of_tendsto (hv'.sub hv).abs
  filter_upwards [ht.eventually hu,ht'.eventually hu'] with i hi hi'
  exact h _ ⟨hi,hp i⟩ _ ⟨hi',hq i⟩

theorem of_cluster (hS : Dense S)
    (h : ∀ w : Inputs d → ℝ, (∀ x ∈ B, Cluster S v x (w x)) → Jump B w R) :
    PairJump B S v R := by
  classical
  unfold PairJump
  by_contra! hn
  have hc (x) : ∃ a, x ∈ B → Cluster S v x a := by
    by_cases hx : x ∈ B
    · obtain ⟨U,hu,ht⟩ := hn x hx
      obtain ⟨a,ha⟩ := has_cluster hS hu ht
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose w hw using hc
  obtain ⟨x,hx,hj⟩ := h w hw
  obtain ⟨U,hu,ht⟩ := hn x hx
  apply (not_frequently.mpr ?_) hj
  apply eventually_nhdsWithin_iff.mpr
  have ho : ∀ᶠ y in 𝓝 x, U ∈ 𝓝 y :=
    eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ U from hu)
  filter_upwards [ho] with y hy
  intro hm
  exact not_lt_of_ge ((hw x hx).bound (hw y hm) hu hy ht)

#print axioms of_cluster


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Phase separation near a smoothed clock

Interpolate all seventeen target phases for every mesh point at
once. The resulting field excludes two gates in every basis
throughout the uncertainty interval of the clock. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}
open SpectralGapMass.PhysicalTimes ClockSpectrum
open _root_.RHTower.PrimeCirclePeriodization hiding phase
open private turn_lipschitz energy_bound from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal

theorem phase_turn (x : Coeff n) (t : ℝ) (i : Index n) :
    phase x t i = turn (energies x i) t := by
  rw [phase,physicalTurns,expTurns_turns,fourier_phase,turn,energies]
  unfold generator
  congr 1
  push_cast
  ring

def Two (x : Coeff n) (v : ℝ) :=
  HasProjectiveCircuitApproximation (n+2) (1/10) 2 (unitaryEvolution (generator x).val v)

variable {A C K : ℝ}

theorem excludes {x : Coeff n} (hC : 0 < C) (hK : 0 < K) (hx : mass x ≤ C*K)
    {v t : ℝ} (h : |v-t| ≤ 1/(100*C*K))
    (ha : ∀ k : Fin 17, ∃ i, phase x t i=expTurns (k.val/17)) :
    ∀ W : unitaryGroup (Index n) ℂ,
      ¬HasProjectiveCircuitApproximation (n+2) (1/10) 2
        (W.val*unitaryEvolution (generator x).val v*star W.val) := by
  choose f hf using ha
  let z (k : Fin 17) := phase x v (f k)
  let a (k : Fin 17) := expTurns (k.val/17)
  have hclose (k) : ‖z k-a k‖ ≤ 1/100 := by
    unfold z a
    rw [← hf,phase_turn,phase_turn]
    apply (turn_lipschitz ..).trans
    apply (mul_le_mul h ((energy_bound x _).trans hx) (abs_nonneg _) (by positivity)).trans_eq
    field_simp
  apply two_gates_excluded _ _ f
  intro i j hij
  have h := root_separation i j hij
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (a i) (z i) (a j)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (z i) (z j) (a j)
  rw [norm_sub_rev (a i) (z i)] at h₁
  change (4:ℝ)/17 ≤ ‖a i-a j‖ at h
  change (21/100:ℝ) ≤ ‖z i-z j‖
  linarith only [h,h₁,h₂,hclose i,hclose j]

/-- A single field defeats every reading in the entire tube around g.
No regularity of the chosen reading within the tube is needed. -/
theorem tube {j : Fin d ↪ Fin (n+2)} {x : Coeff n} (hi : Universal j x)
    (hK : K = ((n+2:ℕ):ℝ)) (hA : A/K ≤ 1) (hC : 0 < C)
    (hx : ∀ u ∈ cube (n+2) d, mass (displaced j x u) ≤ C*K)
    (hd : 18*mesh A C < d)
    {g : Inputs d → ℝ} (hc : Continuous g)
    (hl : ∀ u ∈ cube (n+2) d, threshold (n+2) d+1 ≤ g u) :
    ∃ u ∈ cube (n+2) d, ∀ v : ℝ, |v-g u| ≤ A/K →
      ∀ W : unitaryGroup (Index n) ℂ,
        ¬HasProjectiveCircuitApproximation (n+2) (1/10) 2
          (W.val*unitaryEvolution (generator (displaced j x u)).val v*star W.val) := by
  have hk : 0 < K := by rw [hK]; positivity
  let t (p : Fin (mesh A C)) (u : Inputs d) := g u+offset A C K p
  have ht (p u) (hu : u ∈ cube (n+2) d) : threshold (n+2) d ≤ t p u := by
    unfold t
    linarith only [offset_lower (A:=A) hC hk p,hl u hu,hA]
  let a (l : Fin (mesh A C) × Fin 17) : ℝ := l.2.val/17
  obtain ⟨u,hu,h⟩ := hi t (fun _ => (hc.add continuous_const).continuousOn) ht a Prod.fst
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)
  refine ⟨u,hu,fun v hv => ?_⟩
  obtain ⟨p,hp⟩ := near_mesh hC hk hv
  exact excludes hC hk (hx u hu) hp fun k => h (p,k)

theorem no_selection {j : Fin d ↪ Fin (n+2)} {x : Coeff n} (hi : Universal j x)
    (hK : K = ((n+2:ℕ):ℝ)) (hA : A/K ≤ 1) (hC : 0 < C)
    (hx : ∀ u ∈ cube (n+2) d, mass (displaced j x u) ≤ C*K)
    (hd : 18*mesh A C < d)
    {v : Inputs d → ℝ} (hv : ∀ u ∈ cube (n+2) d, 3*threshold (n+2) d ≤ v u)
    (hf : ∀ u ∈ cube (n+2) d, Two (displaced j x u) (v u)) :
    Jump (cube (n+2) d) v (A/K) := by
  by_contra h
  have he (u) (hu : u ∈ cube (n+2) d) :
      ∀ᶠ w in 𝓝[cube (n+2) d] u, |v w-v u| ≤ A/K := by
    have hh := not_frequently.mp fun hw => h ⟨u,hu,hw⟩
    exact hh.mono fun _ hw => le_of_not_gt hw
  obtain ⟨g,hg,hgv⟩ := smooth_selection (closed_box ..) he
  have ht : 2 ≤ threshold (n+2) d := by
    have hn : 2 ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n+2 by omega)
    refine hn.trans ((pow_one _).ge.trans ?_)
    exact pow_le_pow_right₀ (by linarith only [hn]) (by omega)
  have ht' (u) (hu : u ∈ cube (n+2) d) : threshold (n+2) d+1 ≤ g u := by
    linarith only [ht,hv u hu,(abs_sub_le_iff.mp (hgv u hu)).1,hA]
  obtain ⟨u,hu,hh⟩ := tube hi hK hA hC hx hd hg ht'
  apply hh _ (hgv u hu) 1
  change HasProjectiveCircuitApproximation _ _ _
    (1 * unitaryEvolution _ _ * star (1 : Matrix (Index n) (Index n) ℂ))
  rw [star_one,one_mul,mul_one]
  exact hf u hu

#print axioms tube
#print axioms no_selection


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Transferring a selected lag to the frozen Hamiltonian

Move the earlier fit locally at its own fixed date, then subtract.
The transport back to the original chain costs the lag times the
field displacement, independently of either absolute date. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}
open SpectralGapMass.PhysicalTimes ClockSpectrum
open _root_.RHTower.PrimeCirclePeriodization hiding phase
open BlockDilations.AdaptiveCuts

theorem movement (j : Fin d ↪ Fin (n+2)) (x : Coeff n) {u : Inputs d}
    (hu : u ∈ box d ρ) :
    ‖(generator x).val-(generator (displaced j x u)).val‖ ≤ d*ρ := by
  classical
  simp only [generator,pathHamiltonian_eq_sum,←sum_sub_distrib,←sub_smul]
  apply (norm_sum_le _ _).trans
  have h (l : PathLabel n) :
      |x l-displaced j x u l| ≤ ∑ i, |if l=axisIndex j i then u i else 0| := by
    rw [displaced,show ∀ a b : ℝ, a-(a+b) = -b by intros; ring,abs_neg]
    exact abs_sum_le_sum_abs ..
  have he (i : Fin d) : (∑ l, |if l=axisIndex j i then u i else 0|) = |u i| := by
    simp [apply_ite abs]
  simp only [norm_smul,norm_finitePauliMatrix,mul_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  apply (sum_le_sum (fun l _ => h l)).trans
  rw [sum_comm]
  simp_rw [he]
  exact (sum_le_sum (fun i _ => hu i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem transfer {x y : Coeff n} {s : ℕ} {e f t : ℝ}
    (h : |t| * ‖(generator y).val-(generator x).val‖ ≤ f-e)
    (hc : HasProjectiveCircuitApproximation (n+2) e s (unitaryEvolution (generator x).val t)) :
    HasProjectiveCircuitApproximation (n+2) f s (unitaryEvolution (generator y).val t) := by
  obtain ⟨z,hz,C,hC,he⟩ := hc
  refine ⟨z,hz,C,hC,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (unitaryEvolution (generator x).val t) _).trans
  apply (add_le_add ((norm_unitaryEvolution_sub_le _ _ (generator y).2 (generator x).2 t).trans h)
    he).trans_eq
  ring

def Floor (x : Coeff n) (a R : ℝ) :=
  ∀ h : ℝ, a ≤ |h| → |h| ≤ R →
    ¬ HasProjectiveCircuitApproximation (n+2) (1/4) 4
      (unitaryEvolution (generator x).val h)

theorem lag {x : Coeff n} {j : Fin d ↪ Fin (n+2)} {v : Inputs d → ℝ}
    {a R : ℝ} (hf : Floor x a R) (_hp : 0 ≤ ρ) (hr : R*(d*ρ) ≤ 1/25)
    (hv : ∀ u ∈ box d ρ, Two (displaced j x u) (v u))
    (hs : Jump (box d ρ) v a) : Jump (box d ρ) v R := by
  obtain ⟨u,hu,h⟩ := hs
  let H (w : Inputs d) := (generator (displaced j x w)).val
  have hc : Continuous H := (LevelCurves.field_continuous n).comp (continuous_displaced j x)
  have h₀ : ∀ᶠ w in 𝓝 u, |v u| * ‖H w-H u‖ < 11/100-1/10 :=
    (continuous_const.mul (hc.sub continuous_const).norm).continuousAt.eventually
      (gt_mem_nhds (show |v u| * ‖H u-H u‖ < 11/100-1/10 by norm_num))
  refine ⟨u,hu,?_⟩
  by_contra hn
  apply (not_frequently.mpr ?_) h
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h₀,eventually_nhdsWithin_iff.mp (not_frequently.mp hn)] with w hw ht
  intro hm ha
  let G := generator (displaced j x w)
  have h₁ : HasProjectiveCircuitApproximation (n+2) (11/100) 2
      (unitaryEvolution G.val (v u)) := transfer hw.le (hv u hu)
  have h₂ := affordable_add_time G (x:= -v u) (y:=v w) (h₁.neg_time G) (hv w hm)
  rw [show -v u+v w=v w-v u by ring] at h₂
  have ht' : |v w-v u| ≤ R := le_of_not_gt (ht hm)
  apply hf _ ha.le ht'
  apply transfer (x:=displaced j x w) _ h₂
  exact (mul_le_mul ht' (movement j x hm) (norm_nonneg _)
    ((abs_nonneg _).trans ht')).trans (hr.trans (by norm_num))

theorem lag_price {k : ℕ} (hk : 25 ≤ k) (hd : d ≤ k) {R : ℝ}
    (hr : R ≤ (k:ℝ)^2) : R*(d*radius k d) ≤ 1/25 := by
  have hp : 25 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 1 ≤ (k:ℝ) := by linarith only [hp]
  have h₀ : 0 < (k:ℝ) := by linarith only [h₁]
  have hb : (k:ℝ)^4 ≤ (k:ℝ)^(40*(d+1)^2) :=
    pow_le_pow_right₀ h₁ (by
      have : 0 < (d+1)^2 := by positivity
      omega)
  have hr' : 0 ≤ radius k d := (radius_pos (by omega)).le
  apply (mul_le_mul hr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hr')
    (by positivity) (sq_nonneg _)).trans
  rw [←mul_assoc,radius,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  apply le_trans _ hb
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (k:ℝ)^3 by positivity)]

#print axioms lag
#print axioms lag_price


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
