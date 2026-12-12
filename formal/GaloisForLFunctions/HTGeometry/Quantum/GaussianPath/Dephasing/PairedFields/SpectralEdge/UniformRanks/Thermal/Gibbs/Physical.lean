import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Path
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Physical

/-! # Essential jumps of the first visits at growing budgets

The controlled rows already work at the earliest possible crossing.
A smoothed date would stay in the same time band on radial segments,
giving two opposite points with a forbidden small date difference. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}
open SharpOccupation LocalPatches LocalPatches.PhysicalSpeed
open PrescribedTimes PrecisionReturns ReturnExcursions.Iterated
variable {K L s : ℕ} {ρ H : ℝ} {F : Finset ℂ}

private theorem sizes (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1024 ≤ room L (n+2) ∧
      ((n+2:ℕ):ℝ) ≤ room L (n+2) ∧ room L (n+2)^15 ≤ 2^(n+2) := by
  filter_upwards [growth L,eventually_ge_atTop 1024] with n h hn
  let R := room L (n+2)
  let K := n+2
  have hK : 1024 ≤ (K:ℝ) := by exact_mod_cast (show 1024 ≤ K by omega)
  have he : (K:ℝ) ≤ R := by
    apply le_trans _ h.2.1
    have hl : 1 ≤ (K:ℝ) := by linarith only [hK]
    exact (le_self_pow₀ hl (by norm_num : 5 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2^16))
  refine ⟨hK.trans he,he,?_⟩
  have hb : R^16 ≤ 2^(K+1) := h.2.2.1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.div_le_self ..)))
  have hr : 2 ≤ R := h.1
  have hp : 0 < R := by linarith only [hr]
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 2)
  exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ R^15)).trans
    (by rw [←pow_succ,←pow_succ];exact hb)

private theorem earliest (hr : 1024 ≤ R) (hD : R^15 ≤ 2^K) (ht : 2^K ≤ T*R) :
    0 < T ∧ R^14 ≤ T := by
  have hp : 0 < R := by linarith only [hr]
  exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) hp.le,
    le_of_mul_le_mul_right (by rw [←pow_succ];exact hD.trans ht) hp⟩

private theorem radial_price (hr : 1024 ≤ R) (hk : (K:ℝ) ≤ R) (ht : R^14 ≤ T)
    (hH : H ≤ (K:ℝ)^2) :
    H*((K:ℝ)*(R/T)) ≤ 1/25 := by
  have hp : 0 < R := by linarith only [hr]
  have ht' : 0 < T := lt_of_lt_of_le (by positivity) ht
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ ht' (by norm_num),one_mul]
  have hu : H ≤ R^2 := hH.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hu (mul_le_mul_of_nonneg_right hk hp.le) (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 25)).trans
  calc
    _ ≤ R^2*(R*R)*R := mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)
    _ = R^5 := by ring
    _ ≤ R^14 := pow_le_pow_right₀ (by linarith only [hr]) (by norm_num)
    _ ≤ T := ht

private theorem steps_cost (hr : 1024 ≤ R) (hk : (K:ℝ) ≤ R) (ht : R^14 ≤ T)
    (hn : ∃ m : ℕ, (m:ℝ)=R^3) :
    ∃ m : ℕ, 0 < m ∧ 200*(K:ℝ)*R ≤ m ∧ 4*(m:ℝ)+2 ≤ T/100 := by
  obtain ⟨m,hm⟩ := hn
  have hp : 0 < R := by linarith only [hr]
  have hu : 1 ≤ R := by linarith only [hr]
  refine ⟨m,Nat.cast_pos.mp (show (0:ℝ) < m by rw [hm]; positivity),?_,?_⟩
  · rw [hm]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hr] : (200:ℝ) ≤ R) hk (Nat.cast_nonneg _) hp.le) hp.le).trans_eq
    ring
  rw [hm,le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  have hl : (4*R^3+2)*100 ≤ R^3*R := by
    linarith only [show 1 ≤ R^3 from one_le_pow₀ hu,mul_le_mul_of_nonneg_left hr (pow_pos hp 3).le]
  exact hl.trans (by rw [←pow_succ];exact (pow_le_pow_right₀ hu (by norm_num : 4 ≤ 14)).trans ht)

private theorem cap {r : ℕ} (h : 4 ≤ r) : 2 ≤ delay r := by
  unfold delay span
  push_cast
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (by norm_num : (2:ℝ)*2 ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem moving_dates {r : ℕ}
    (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 1024 ≤ R) (hk : ((n+2:ℕ):ℝ) ≤ R) (hD : R^15 ≤ 2^(n+2))
    (hN : ∃ m : ℕ, (m:ℝ)=R^3)
    (h : 8192+128*F.card ≤ r+1) (hl : r+1 ≤ n+2) (hK : n+2 ≤ (r+1)^32)
    (hs : s ≤ allowance (n+2) (r+1)) (hc : target (r+1) x R)
    (hf : Fence x H) (hH : 6 ≤ H) (hρ : H*((n+2:ℕ)*ρ) ≤ 1/25)
    {v : Inputs (n+2) → ℝ} (hv : ∀ u ∈ box (n+2) ρ, Fit (field x u) s (v u))
    (hT : 2^(n+2) ≤ v 0*R) (hu : R/v 0 ≤ ρ) :
    Jump (box (n+2) ρ) v H := by
  by_contra h'
  have hw (u) (hu' : u ∈ box (n+2) ρ) : warm x u (v u) := by
    obtain ⟨z,hz,C,hC,he⟩ := hv u hu'
    exact ⟨z,hz,C,hC.trans (hs.trans (Nat.div_le_div_right hl)),he⟩
  obtain ⟨g,hg,he⟩ := smooth hf hρ hw h'
  obtain ⟨ht,ht'⟩ := earliest hr hD hT
  obtain ⟨m,hm,hm',hc'⟩ := steps_cost hr hk ht' hN
  obtain ⟨u,hg',hb,hj,he',hp⟩ :=
    opposite_path hF hx (by linarith only [hr] : 80 ≤ R) ht hT h hl hK hs hc
  let G := fun z : Inputs (n+2) => g ((v 0)⁻¹ • z)
  have hG : Continuous G := hg.comp (continuous_const.smul continuous_id)
  obtain ⟨i,t,hht,hg''⟩ := balanced hg' hj he' hG
  have h₁ := hb i t hht
  have h₂ : -u i t ∈ box (n+2) R := fun j => by rw [Pi.neg_apply,abs_neg];exact h₁ j
  have hb' := fun z hz => stay hf hH hρ ht hu hm hm' hc' hw rfl hg he (u:=z) hz
  have hu₁ := scale_inside ht hu h₁
  have hu₂ := scale_inside ht hu h₂
  have hd := hp i t hht _ _ (hb' _ h₁) (hb' _ h₂) (hv _ hu₁) (hv _ hu₂)
  apply hd.not_ge
  apply le_trans _ (cap (by omega))
  have hh := he _ hu₁
  unfold G at hg''
  rw [hg''] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add hh ((abs_sub_comm ..).le.trans
    (he _ hu₂))).trans (by norm_num))

def excursions (x : Coeff n) (q : ℕ) (R H : ℝ) :=
  ∀ (D : Set (Inputs (n+2))), (∀ᵐ u ∂volume, u ∈ D) → ∀ (s : ℕ), s ≤ allowance (n+2) q →
    ∀ a : ℝ, PairJump (box (n+2) (R/visit a s x)) (patch x D)
      (fun u => visit a s (field x u)) H

theorem all_dates (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 1024 ≤ R) (hk : ((n+2:ℕ):ℝ) ≤ R) (hD : R^15 ≤ 2^(n+2))
    (hN : ∃ m : ℕ, (m:ℝ)=R^3)
    (h : 8192+128*F.card ≤ q) (hl : q ≤ n+2) (hK : n+2 ≤ q^32)
    (hc : target q x R) (hf : Fence x H) (hH : 6 ≤ H) (hH' : H ≤ ((n+2:ℕ):ℝ)^2)
    (he : Entropy (n+2)) (hm : MaximallyProjectiveEnergy (energies x))
    (hσ : 2^(n+2) ≤ original x*R) :
    excursions x q R H := by
  cases q with
  | zero => omega
  | succ r =>
    intro D hd s hs a
    have hgen := genuine he hm
    have hp : 0 < R := by linarith only [hr]
    have hh : 2^(n+2) ≤ visit a s x*R :=
      hσ.trans (mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (visit_least ..).1.1) hp.le)
    obtain ⟨ht,ht'⟩ := earliest hr hD hh
    have hz : (0 : Inputs (n+2)) ∈ box (n+2) (R/visit a s x) :=
      fun _ => by simpa using (div_pos hp ht).le
    apply of_cluster (dense_patch he hm hd)
    intro v hv
    have hv' := cluster_lower (hv 0 hz) hgen (a:=a) (s:=s) fun y hy =>
      ⟨hy.2.2,(visit_least ..).1⟩
    exact moving_dates hF hx hr hk hD hN h hl hK hs hc hf hH (radial_price hr hk ht' hH')
      (fun u hu => cluster_fit (s:=s) (x:=x) (hv u hu) fun y _ => (visit_least ..).1.2)
      (hh.trans (mul_le_mul_of_nonneg_right hv' hp.le))
      (div_le_div_of_nonneg_left hp.le ht hv')

/-- No lower threshold on the absolute date is imposed. -/
theorem gaussian_excursions :
    ∃ δ > (0:ℝ), ∃ L : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let x := draw (k+1) ω
      let R := room L K
      Genuine x ∧ R^15 ≤ 2^K ∧ 2^K ≤ original x*R ∧
        excursions x (block K) R (horizon δ K) := by
  obtain ⟨L,hg⟩ := gaussian_selection
  obtain ⟨δ,hδ,hf⟩ := gaussian_fence
  obtain ⟨F,_,hF⟩ := scalar_net
  have h₁ := tendsto_add_atTop_nat 1
  have h₃ := tendsto_add_atTop_nat 3
  refine ⟨δ,hδ,L,?_⟩
  filter_upwards [hg,hf,Retimed.light,gaussian_path_all_prefixes_maximally_projective]
    with ω hw hs hx hm
  filter_upwards [hw,hs,hx,h₁.eventually (sizes L),
    h₃.eventually (block_large (8192+128*F.card)),
    h₃.eventually eventually_nearHilbertContinuousCircuitEntropy_lt_projectiveBooleanCarrier]
    with k ha hb hc hd he ht
  obtain ⟨hgen,hR,hσ,hp,hq,hsel⟩ := ha
  have hn : ∃ m : ℕ, (m:ℝ)=(room L (k+3))^3 :=
    ⟨(2^(order L (k+3)/16))^3,by push_cast;rfl⟩
  have htarget := realize hR hd.2.1 (programmable hp hsel)
  exact ⟨hgen,hd.2.2,hσ,all_dates hF hc hd.1 hd.2.1 hd.2.2 hn he hq (block_right _)
    htarget hb.1 (le_max_left ..) hb.2 ht (hm k) hσ⟩

theorem excursions.original (h : excursions x q R H) (hgen : Genuine x)
    {D : Set (Inputs (n+2))} (hd : ∀ᵐ u ∂volume, u ∈ D) (hs : s ≤ allowance (n+2) q) :
    PairJump (box (n+2) (R/visited s x)) (patch x D) (fun u => visited s (field x u)) H := by
  have hh := h D hd s hs 0
  rw [original_date hgen] at hh
  obtain ⟨z,hz,h'⟩ := hh
  refine ⟨z,hz,fun U hu => ?_⟩
  obtain ⟨p,hp,w,hw,hl⟩ := h' U hu
  rw [original_date hp.2.2.2,original_date hw.2.2.2] at hl
  exact ⟨p,hp,w,hw,hl⟩

/-- An explicit polynomial subbudget. -/
theorem allowance_lower (hp : 0 < K) (hk : K ≤ q^32) :
    q.sqrt/(4096*128) ≤ allowance K q := by
  have hn := (Nat.lt_succ_sqrt q).trans_le
    (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=q.sqrt)) (Nat.lt_two_pow_self (n:=q.sqrt)))
  rw [←pow_add] at hn
  have ht : K < 2^((q.sqrt+q.sqrt)*32) := by
    rw [pow_mul]
    exact hk.trans_lt (Nat.pow_lt_pow_left hn (by norm_num))
  have hl := Nat.log_lt_of_lt_pow hp.ne' ht
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4096*(Nat.log 2 K+1))).mpr
  have ha : 4096*(Nat.log 2 K+1) ≤ (4096*128)*q.sqrt := by omega
  apply (Nat.mul_le_mul_left _ ha).trans
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)).trans (Nat.sqrt_le q)

#print axioms moving_dates
#print axioms gaussian_excursions
#print axioms excursions.original
#print axioms allowance_lower

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
