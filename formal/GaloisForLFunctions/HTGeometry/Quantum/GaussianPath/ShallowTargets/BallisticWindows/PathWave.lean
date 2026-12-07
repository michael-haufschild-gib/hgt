import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A wave on a finite path leaves its starting point at a positive speed

On the sites 0, …, L let c' = A c with (A c)_k = c_{k-1} - c_{k+1} and
c(0) = e_0: the coefficients of a Majorana operator evolved by the hopping
chain. The mass ∑ c_k² is one. With X = ∑ k c_k² and J = 2 ∑ c_k c_{k+1},

  X' = J,   J' = 2 c_0² - 2 c_L².

As c_0 ≥ 1/2 up to the date 1/2, the current J reaches 1/4 and keeps it until
the wave arrives at the far end; the weighted mass ∑ 4^k c_k² grows at most
like e^{3τ}, so c_L² ≤ 4^{-L} e^{3τ}. Hence for L = 4m+2 and m-1 ≤ τ ≤ m the
mass beyond the site r is at least 1/64 whenever 16(r+1) ≤ m.
-/

open Finset
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
noncomputable section

/-- The hopping operator of the half line: (hop v)_k = v_{k-1} - v_{k+1}. -/
def hop (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => -v 1
  | k+1 => v k-v (k+2)

section Sums
variable (v : ℕ → ℝ)

theorem sum_mul_hop (M : ℕ) : ∑ k ∈ range (M+1), v k*hop v k= -(v M*v (M+1)) := by
  induction M with
  | zero =>
    rw [sum_range_one]
    change v 0*(-v 1)= -(v 0*v 1)
    ring
  | succ M ih =>
    rw [sum_range_succ,ih]
    change -(v M*v (M+1))+v (M+1)*(v M-v (M+2))= -(v (M+1)*v (M+2))
    ring

theorem sum_pos_hop (M : ℕ) :
    ∑ k ∈ range (M+1), (k:ℝ)*(v k*hop v k)=
      ∑ k ∈ range M, v k*v (k+1)-(M:ℝ)*(v M*v (M+1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    change ∑ k ∈ range M, v k*v (k+1)-(M:ℝ)*(v M*v (M+1))+
      ((M+1:ℕ):ℝ)*(v (M+1)*(v M-v (M+2)))=
        ∑ k ∈ range M, v k*v (k+1)+v M*v (M+1)-((M+1:ℕ):ℝ)*(v (M+1)*v (M+2))
    push_cast
    ring

theorem sum_cur_hop (M : ℕ) :
    ∑ k ∈ range (M+1), (hop v k*v (k+1)+v k*hop v (k+1))=
      v 0^2-v (M+1)^2-v M*v (M+2) := by
  induction M with
  | zero =>
    rw [sum_range_one]
    change -v 1*v 1+v 0*(v 0-v 2)=v 0^2-v 1^2-v 0*v 2
    ring
  | succ M ih =>
    rw [sum_range_succ,ih]
    change v 0^2-v (M+1)^2-v M*v (M+2)+((v M-v (M+2))*v (M+2)+v (M+1)*(v (M+1)-v (M+3)))=
      v 0^2-v (M+2)^2-v (M+1)*v (M+3)
    ring

theorem sum_weight_hop (M : ℕ) :
    ∑ k ∈ range (M+1), (4:ℝ)^k*(v k*hop v k)=
      3*∑ k ∈ range M, (4:ℝ)^k*(v k*v (k+1))-(4:ℝ)^M*(v M*v (M+1)) := by
  induction M with
  | zero =>
    rw [sum_range_one,sum_range_zero]
    change (4:ℝ)^0*(v 0*(-v 1))=3*0-(4:ℝ)^0*(v 0*v 1)
    ring
  | succ M ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    change 3*∑ k ∈ range M, (4:ℝ)^k*(v k*v (k+1))-(4:ℝ)^M*(v M*v (M+1))+
      (4:ℝ)^(M+1)*(v (M+1)*(v M-v (M+2)))=
        3*(∑ k ∈ range M, (4:ℝ)^k*(v k*v (k+1))+(4:ℝ)^M*(v M*v (M+1)))-
          (4:ℝ)^(M+1)*(v (M+1)*v (M+2))
    rw [pow_succ]
    ring

end Sums

/-- A solution of c' = A c on the sites 0, …, L started at the site 0. -/
structure IsPathWave (L : ℕ) (c : ℝ → ℕ → ℝ) : Prop where
  far : ∀ τ k, L < k → c τ k=0
  init : ∀ k, c 0 k=if k=0 then 1 else 0
  deriv : ∀ τ k, k ≤ L → HasDerivAt (fun r => c r k) (hop (c τ) k) τ

namespace IsPathWave
variable {L : ℕ} {c : ℝ → ℕ → ℝ} (hc : IsPathWave L c)
include hc

theorem hasDerivAt_sq (τ : ℝ) {k : ℕ} (hk : k ≤ L) :
    HasDerivAt (fun r => c r k^2) (2*(c τ k*hop (c τ) k)) τ := by
  have h : HasDerivAt (fun r => c r k*c r k) (hop (c τ) k*c τ k+c τ k*hop (c τ) k) τ :=
    (hc.deriv τ k hk).fun_mul (hc.deriv τ k hk)
  have e : (fun r => c r k^2)=fun r => c r k*c r k := funext fun r => sq _
  have e' : 2*(c τ k*hop (c τ) k)=hop (c τ) k*c τ k+c τ k*hop (c τ) k := by ring
  rw [e,e']
  exact h

theorem init_sum (w : ℕ → ℝ) : ∑ k ∈ range (L+1), w k*c 0 k^2=w 0 := by
  rw [sum_range_succ']
  have h0 : ∑ k ∈ range L, w (k+1)*c 0 (k+1)^2=0 := sum_eq_zero fun k _ => by
    rw [hc.init (k+1),if_neg (Nat.succ_ne_zero k)]
    ring
  rw [h0,hc.init 0,if_pos rfl]
  ring

/-- **Mass.** -/
theorem mass (τ : ℝ) : ∑ k ∈ range (L+1), c τ k^2=1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ k ∈ range (L+1), c r k^2) 0 s := by
    have h := HasDerivAt.fun_sum (u := range (L+1)) (A := fun k r => c r k^2)
      (A' := fun k => 2*(c s k*hop (c s) k)) (x := s)
      fun k hk => hc.hasDerivAt_sq s (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have e : ∑ k ∈ range (L+1), 2*(c s k*hop (c s) k)=0 := by
      rw [←mul_sum,sum_mul_hop,hc.far s (L+1) (Nat.lt_succ_self L),mul_zero,neg_zero,mul_zero]
    rwa [e] at h
  have hconst : ∑ k ∈ range (L+1), c τ k^2=∑ k ∈ range (L+1), c 0 k^2 :=
    is_const_of_deriv_eq_zero (f := fun r => ∑ k ∈ range (L+1), c r k^2)
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) τ 0
  have h1 := hc.init_sum fun _ => 1
  simp only [one_mul] at h1
  rw [hconst,h1]

theorem sq_le_one (τ : ℝ) {k : ℕ} (hk : k ≤ L) : c τ k^2 ≤ 1 := by
  have h := single_le_sum (f := fun k => c τ k^2) (fun i _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [hc.mass τ] at h
  exact h

/-- The wave stays at its starting point for a while. -/
theorem head_ge (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) : 1-τ ≤ c τ 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r => c r 0) (-c s 1) s := hc.deriv s 0 (Nat.zero_le L)
  have hb (s : ℝ) : -1 ≤ _root_.deriv (fun r => c r 0) s := by
    rw [(hd s).deriv]
    have h1 := hc.sq_le_one s hL
    nlinarith only [h1,sq_nonneg (c s 1-1)]
  have h := mul_sub_le_image_sub_of_le_deriv (f := fun r => c r 0)
    (fun s => (hd s).differentiableAt) hb hτ
  have h0 : c 0 0=1 := by rw [hc.init 0,if_pos rfl]
  change -1*(τ-0) ≤ c τ 0-c 0 0 at h
  rw [h0] at h
  linarith only [h]

/-- **Finite speed.** The weighted mass grows at most exponentially. -/
theorem weight_le {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ k ∈ range (L+1), (4:ℝ)^k*c τ k^2 ≤ Real.exp (3*τ) := by
  obtain ⟨Φ,hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ=fun r => ∑ k ∈ range (L+1), (4:ℝ)^k*c r k^2 := ⟨_,rfl⟩
  have hΦa (s : ℝ) : Φ s=∑ k ∈ range (L+1), (4:ℝ)^k*c s k^2 := by rw [hΦ]
  have hd (s : ℝ) : HasDerivAt Φ (6*∑ k ∈ range L, (4:ℝ)^k*(c s k*c s (k+1))) s := by
    rw [hΦ]
    have h := HasDerivAt.fun_sum (u := range (L+1)) (A := fun k r => (4:ℝ)^k*c r k^2)
      (A' := fun k => (4:ℝ)^k*(2*(c s k*hop (c s) k))) (x := s)
      fun k hk => (hc.hasDerivAt_sq s (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _
    have e : ∑ k ∈ range (L+1), (4:ℝ)^k*(2*(c s k*hop (c s) k))=
        6*∑ k ∈ range L, (4:ℝ)^k*(c s k*c s (k+1)) := by
      have e1 : ∑ k ∈ range (L+1), (4:ℝ)^k*(2*(c s k*hop (c s) k))=
          2*∑ k ∈ range (L+1), (4:ℝ)^k*(c s k*hop (c s) k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [e1,sum_weight_hop,hc.far s (L+1) (Nat.lt_succ_self L)]
      ring
    rwa [e] at h
  have hle (s : ℝ) : 6*∑ k ∈ range L, (4:ℝ)^k*(c s k*c s (k+1)) ≤ 3*Φ s := by
    have h1 : ∀ k ∈ range L, 4*((4:ℝ)^k*(c s k*c s (k+1))) ≤
        (4:ℝ)^k*c s k^2+(4:ℝ)^(k+1)*c s (k+1)^2 := fun k _ => by
      have h4 : (4:ℝ)^k=2^k*2^k := by
        rw [←mul_pow]
        norm_num
      have hsq := sq_nonneg ((2:ℝ)^k*c s k-(2:ℝ)^k*2*c s (k+1))
      rw [pow_succ (4:ℝ),h4]
      nlinarith only [hsq]
    have h2 := sum_le_sum h1
    rw [←mul_sum,sum_add_distrib] at h2
    have h3 : ∑ k ∈ range L, (4:ℝ)^k*c s k^2 ≤ Φ s := by
      rw [hΦa,sum_range_succ]
      have h : 0 ≤ (4:ℝ)^L*c s L^2 := by positivity
      linarith only [h]
    have h4 : ∑ k ∈ range L, (4:ℝ)^(k+1)*c s (k+1)^2 ≤ Φ s := by
      rw [hΦa,sum_range_succ']
      have h : 0 ≤ (4:ℝ)^0*c s 0^2 := by positivity
      linarith only [h]
    linarith only [h2,h3,h4]
  have hΨ (s : ℝ) : HasDerivAt (fun r => Φ r*Real.exp (r*(-3)))
      (6*(∑ k ∈ range L, (4:ℝ)^k*(c s k*c s (k+1)))*Real.exp (s*(-3))+
        Φ s*(Real.exp (s*(-3))*(-3))) s :=
    (hd s).fun_mul (hasDerivAt_mul_const (-3:ℝ)).exp
  have hanti : Antitone (fun r => Φ r*Real.exp (r*(-3))) :=
    antitone_of_deriv_nonpos (fun s => (hΨ s).differentiableAt) fun s => by
      rw [(hΨ s).deriv]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hle s)) (Real.exp_pos (s*(-3))).le]
  have h0 : Φ τ*Real.exp (τ*(-3)) ≤ Φ 0*Real.exp (0*(-3)) := hanti hτ
  have hΦ0 : Φ 0=1 := by
    rw [hΦa]
    have h := hc.init_sum fun k => (4:ℝ)^k
    rw [h,pow_zero]
  rw [hΦ0,zero_mul,Real.exp_zero,mul_one] at h0
  have he : Real.exp (τ*(-3))*Real.exp (3*τ)=1 := by
    rw [←Real.exp_add,show τ*(-3)+3*τ=0 by ring,Real.exp_zero]
  have h1 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (3*τ)).le
  rw [mul_assoc,he,mul_one,one_mul] at h1
  rw [←hΦa]
  exact h1

theorem far_le {τ : ℝ} (hτ : 0 ≤ τ) : (4:ℝ)^L*c τ L^2 ≤ Real.exp (3*τ) :=
  (single_le_sum (f := fun k => (4:ℝ)^k*c τ k^2) (fun i _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_self L))).trans (hc.weight_le hτ)

/-- **Position.** X' = J. -/
theorem hasDerivAt_position (s : ℝ) :
    HasDerivAt (fun r => ∑ k ∈ range (L+1), (k:ℝ)*c r k^2)
      (2*∑ k ∈ range L, c s k*c s (k+1)) s := by
  have h := HasDerivAt.fun_sum (u := range (L+1)) (A := fun k r => (k:ℝ)*c r k^2)
    (A' := fun k => (k:ℝ)*(2*(c s k*hop (c s) k))) (x := s)
    fun k hk => (hc.hasDerivAt_sq s (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _
  have e : ∑ k ∈ range (L+1), (k:ℝ)*(2*(c s k*hop (c s) k))=
      2*∑ k ∈ range L, c s k*c s (k+1) := by
    have e1 : ∑ k ∈ range (L+1), (k:ℝ)*(2*(c s k*hop (c s) k))=
        2*∑ k ∈ range (L+1), (k:ℝ)*(c s k*hop (c s) k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e1,sum_pos_hop,hc.far s (L+1) (Nat.lt_succ_self L)]
    ring
  rwa [e] at h

/-- **Current.** J' = 2 c_0² - 2 c_L². -/
theorem hasDerivAt_current (hL : 1 ≤ L) (s : ℝ) :
    HasDerivAt (fun r => 2*∑ k ∈ range L, c r k*c r (k+1)) (2*c s 0^2-2*c s L^2) s := by
  obtain ⟨M,rfl⟩ : ∃ M, L=M+1 := ⟨L-1,by omega⟩
  have h : HasDerivAt (fun r => 2*∑ k ∈ range (M+1), c r k*c r (k+1))
      (2*∑ k ∈ range (M+1), (hop (c s) k*c s (k+1)+c s k*hop (c s) (k+1))) s :=
    (HasDerivAt.fun_sum (u := range (M+1)) (A := fun k r => c r k*c r (k+1))
      (A' := fun k => hop (c s) k*c s (k+1)+c s k*hop (c s) (k+1)) (x := s)
      fun k hk => (hc.deriv s k (by
        have := mem_range.mp hk
        omega)).fun_mul (hc.deriv s (k+1) (by
        have := mem_range.mp hk
        omega))).const_mul (2:ℝ)
  have e : 2*∑ k ∈ range (M+1), (hop (c s) k*c s (k+1)+c s k*hop (c s) (k+1))=
      2*c s 0^2-2*c s (M+1)^2 := by
    rw [sum_cur_hop,hc.far s (M+2) (by omega)]
    ring
  rwa [e] at h

/-- **Ballistic drift.** While the far end carries mass at most δ, the mean
position grows at the rate 1/4 - 2δT. -/
theorem position_ge (hL : 1 ≤ L) {δ T τ : ℝ} (hδ : ∀ s, 0 ≤ s → s ≤ T → c s L^2 ≤ δ)
    (h1 : 1/2 ≤ τ) (h2 : τ ≤ T) :
    (1/4-2*δ*T)*(τ-1/2) ≤ ∑ k ∈ range (L+1), (k:ℝ)*c τ k^2 := by
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans (hδ 0 le_rfl (by linarith only [h1,h2]))
  obtain ⟨J,hJ⟩ : ∃ J : ℝ → ℝ, J=fun r => 2*∑ k ∈ range L, c r k*c r (k+1) := ⟨_,rfl⟩
  have hJa (s : ℝ) : J s=2*∑ k ∈ range L, c s k*c s (k+1) := by rw [hJ]
  have hJd (s : ℝ) : HasDerivAt J (2*c s 0^2-2*c s L^2) s := by
    rw [hJ]
    exact hc.hasDerivAt_current hL s
  have hJ0 : J 0=0 := by
    rw [hJa]
    have h0 : ∑ k ∈ range L, c 0 k*c 0 (k+1)=0 := sum_eq_zero fun k _ => by
      rw [hc.init (k+1),if_neg (Nat.succ_ne_zero k),mul_zero]
    rw [h0,mul_zero]
  have hJcont : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJd s).continuousAt
  have hJdiff : Differentiable ℝ J := fun s => (hJd s).differentiableAt
  -- the current at the date 1/2
  have hhalf : 1/4-δ ≤ J (1/2) := by
    have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0:ℝ) (1/2)) (f := J)
      (C := 1/2-2*δ) hJcont.continuousOn hJdiff.differentiableOn (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hJd s).deriv]
        have hh := hc.head_ge hL hs.1.le
        have hf := hδ s hs.1.le (by linarith only [hs.2,h1,h2])
        nlinarith only [hh,hf,hs.2])
      0 (Set.left_mem_Icc.mpr (by norm_num)) (1/2) (Set.right_mem_Icc.mpr (by norm_num))
      (by norm_num)
    rw [hJ0] at h
    linarith only [h]
  -- the current on [1/2, T]
  have hlate : ∀ s, 1/2 ≤ s → s ≤ T → 1/4-2*δ*T ≤ J s := by
    intro s hs1 hs2
    have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (1/2:ℝ) s) (f := J)
      (C := -(2*δ)) hJcont.continuousOn hJdiff.differentiableOn (fun r hr => by
        rw [interior_Icc] at hr
        rw [(hJd r).deriv]
        have hf := hδ r (by linarith only [hr.1]) (by linarith only [hr.2,hs2])
        nlinarith only [hf,sq_nonneg (c r 0)])
      (1/2) (Set.left_mem_Icc.mpr hs1) s (Set.right_mem_Icc.mpr hs1) hs1
    have h3 : δ*s ≤ δ*T := mul_le_mul_of_nonneg_left hs2 hδ0
    linarith only [h,hhalf,h3]
  -- the position
  obtain ⟨X,hX⟩ : ∃ X : ℝ → ℝ, X=fun r => ∑ k ∈ range (L+1), (k:ℝ)*c r k^2 := ⟨_,rfl⟩
  have hXa (s : ℝ) : X s=∑ k ∈ range (L+1), (k:ℝ)*c s k^2 := by rw [hX]
  have hXd (s : ℝ) : HasDerivAt X (J s) s := by
    rw [hX,hJa]
    exact hc.hasDerivAt_position s
  have hXcont : Continuous X := continuous_iff_continuousAt.mpr fun s => (hXd s).continuousAt
  have hXdiff : Differentiable ℝ X := fun s => (hXd s).differentiableAt
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (1/2:ℝ) τ) (f := X)
    (C := 1/4-2*δ*T) hXcont.continuousOn hXdiff.differentiableOn (fun r hr => by
      rw [interior_Icc] at hr
      rw [(hXd r).deriv]
      exact hlate r hr.1.le (by linarith only [hr.2,h2]))
    (1/2) (Set.left_mem_Icc.mpr h1) τ (Set.right_mem_Icc.mpr h1) h1
  have hX0 : 0 ≤ X (1/2) := by
    rw [hXa]
    exact sum_nonneg fun k _ => by positivity
  rw [←hXa]
  linarith only [h,hX0]

/-- The mean position is carried by the mass beyond r. -/
theorem position_le (τ : ℝ) (r : ℕ) :
    ∑ k ∈ range (L+1), (k:ℝ)*c τ k^2 ≤
      r+(L:ℝ)*∑ k ∈ range (L+1), (if r < k then c τ k^2 else 0) := by
  have h1 : ∀ k ∈ range (L+1), (k:ℝ)*c τ k^2 ≤
      (r:ℝ)*c τ k^2+(L:ℝ)*(if r < k then c τ k^2 else 0) := fun k hk => by
    have hkL : (k:ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsq := sq_nonneg (c τ k)
    by_cases h : r < k
    · rw [if_pos h]
      nlinarith only [mul_le_mul_of_nonneg_right hkL hsq,
        mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) hsq]
    · rw [if_neg h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_lt h) hsq
  have h2 := sum_le_sum h1
  rw [sum_add_distrib,←mul_sum,←mul_sum,hc.mass τ,mul_one] at h2
  exact h2

end IsPathWave

/-- **Tail mass.** On the path with 4m+3 sites, at dates m-1 ≤ τ ≤ m, the
mass beyond the site r is at least 1/64 when 16(r+1) ≤ m. -/
theorem IsPathWave.tail_mass {m : ℕ} {c : ℝ → ℕ → ℝ} (hc : IsPathWave (4*m+2) c) {τ : ℝ}
    (h1 : (m:ℝ)-1 ≤ τ) (h2 : τ ≤ m) {r : ℕ} (hr : 16*(r+1) ≤ m) :
    1/64 ≤ ∑ k ∈ range (4*m+2+1), (if r < k then c τ k^2 else 0) := by
  have hm16 : (16:ℝ)*((r:ℝ)+1) ≤ m := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hx : (0:ℝ) < 4^m := by positivity
  have hmpow : (m:ℝ) ≤ 4^m := by
    have h : m < 4^m := Nat.lt_pow_self (by norm_num)
    exact_mod_cast h.le
  obtain ⟨δ,hδd⟩ : ∃ δ : ℝ, δ=1/(16*4^m) := ⟨_,rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδd]
    positivity
  have hδx : δ*(16*4^m)=1 := by
    rw [hδd]
    exact one_div_mul_cancel (by positivity)
  have hfar : ∀ s, 0 ≤ s → s ≤ (m:ℝ) → c s (4*m+2)^2 ≤ δ := by
    intro s hs0 hs
    have h := hc.far_le hs0
    have he : Real.exp (3*s) ≤ 4^(3*m) := by
      calc Real.exp (3*s) ≤ Real.exp (((3*m:ℕ):ℝ)*1) := by
            apply Real.exp_le_exp.mpr
            push_cast
            linarith only [hs]
        _ = Real.exp 1^(3*m) := Real.exp_nat_mul 1 (3*m)
        _ ≤ 4^(3*m) := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by linarith only [Real.exp_one_lt_d9]) _
    have e : (4:ℝ)^(4*m+2)=4^(3*m)*(16*4^m) := by
      rw [show 4*m+2=3*m+(m+2) by omega,pow_add,pow_add]
      ring
    rw [e] at h
    have hp : (0:ℝ) < 4^(3*m) := by positivity
    have h' : (4:ℝ)^(3*m)*(c s (4*m+2)^2*(16*4^m)) ≤ 4^(3*m)*(δ*(16*4^m)) := by
      rw [hδx]
      linarith only [h,he]
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h' hp) (by positivity)
  have hτ : 1/2 ≤ τ := by linarith only [h1,hm16,hr0]
  have hpos := hc.position_ge (by omega) hfar hτ h2
  have hle := hc.position_le τ r
  have hδm : δ*(m:ℝ) ≤ 1/16 := by
    have h := mul_le_mul_of_nonneg_left hmpow hδ0
    linarith only [h,hδx]
  have hcoef : 0 ≤ (1/4-2*δ*(m:ℝ)-1/8)*(τ-1/2) :=
    mul_nonneg (by linarith only [hδm]) (by linarith only [hτ])
  push_cast at hle
  obtain ⟨S,hS⟩ : ∃ S : ℝ, S=∑ k ∈ range (4*m+2+1), (if r < k then c τ k^2 else 0) := ⟨_,rfl⟩
  rw [←hS] at hle ⊢
  have hLpos : (0:ℝ) < 4*(m:ℝ)+2 := by positivity
  refine le_of_mul_le_mul_left ?_ hLpos
  linarith only [hpos,hle,hcoef,h1,hm16]

section Existence
variable (L : ℕ)

private abbrev Vec := Fin (L+1) → ℝ

/-- The hopping matrix of the path with L+1 sites. -/
private def hopMatrix : Matrix (Fin (L+1)) (Fin (L+1)) ℝ :=
  Matrix.of fun i j => (if j.val+1=i.val then (1:ℝ) else 0)-(if i.val+1=j.val then (1:ℝ) else 0)

private def hopCLM : Vec L →L[ℝ] Vec L :=
  LinearMap.toContinuousLinearMap (hopMatrix L).mulVecLin

local instance : NormedAlgebra ℚ (Vec L →L[ℝ] Vec L) := .restrictScalars ℚ ℝ _

private def waveVec (τ : ℝ) : Vec L :=
  NormedSpace.exp (τ • hopCLM L) (Pi.single 0 1)

/-- The wave on the path with L+1 sites started at the site 0. -/
def pathWave (τ : ℝ) (k : ℕ) : ℝ :=
  if h : k ≤ L then waveVec L τ ⟨k,Nat.lt_succ_of_le h⟩ else 0

private theorem waveVec_deriv (τ : ℝ) :
    HasDerivAt (waveVec L) ((hopMatrix L).mulVec (waveVec L τ)) τ := by
  have h := (hasDerivAt_exp_smul_const' (hopCLM L) τ).clm_apply
    (hasDerivAt_const τ (Pi.single (0 : Fin (L+1)) (1:ℝ)))
  rw [map_zero,add_zero] at h
  exact h

private theorem mulVec_wave (τ : ℝ) (k : ℕ) (hk : k ≤ L) :
    (hopMatrix L).mulVec (waveVec L τ) ⟨k,Nat.lt_succ_of_le hk⟩=hop (pathWave L τ) k := by
  have hw (j : Fin (L+1)) : waveVec L τ j=pathWave L τ j.val := by
    unfold pathWave
    rw [dif_pos (Nat.lt_succ_iff.mp j.isLt)]
  have e : (hopMatrix L).mulVec (waveVec L τ) ⟨k,Nat.lt_succ_of_le hk⟩=
      ∑ j ∈ range (L+1), ((if j+1=k then pathWave L τ j else 0)-
        (if k+1=j then pathWave L τ j else 0)) := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => (if j+1=k then pathWave L τ j else 0)-
      (if k+1=j then pathWave L τ j else 0)) (L+1)]
    change ∑ j, hopMatrix L ⟨k,Nat.lt_succ_of_le hk⟩ j*waveVec L τ j=_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw j]
    change ((if j.val+1=k then (1:ℝ) else 0)-(if k+1=j.val then (1:ℝ) else 0))*
      pathWave L τ j.val=_
    split_ifs <;> ring
  rw [e,sum_sub_distrib,sum_ite_eq]
  cases k with
  | zero =>
    have h1 : ∑ j ∈ range (L+1), (if j+1=0 then pathWave L τ j else 0)=0 :=
      sum_eq_zero fun j _ => if_neg (Nat.succ_ne_zero j)
    rw [h1]
    change 0-(if 1 ∈ range (L+1) then pathWave L τ 1 else 0)= -pathWave L τ 1
    by_cases h : 1 ≤ L
    · rw [if_pos (mem_range.mpr (by omega)),zero_sub]
    · have h0 : pathWave L τ 1=0 := dif_neg h
      rw [if_neg (by
        rw [mem_range]
        omega),h0,sub_zero,neg_zero]
  | succ k' =>
    simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    change pathWave L τ k'-(if k'+2 ∈ range (L+1) then pathWave L τ (k'+2) else 0)=
      pathWave L τ k'-pathWave L τ (k'+2)
    by_cases h : k'+2 ≤ L
    · rw [if_pos (mem_range.mpr (by omega))]
    · have h0 : pathWave L τ (k'+2)=0 := dif_neg h
      rw [if_neg (by
        rw [mem_range]
        omega),h0]

/-- **Existence of the wave.** -/
theorem isPathWave_pathWave : IsPathWave L (pathWave L) where
  far τ k hk := dif_neg (by omega)
  init k := by
    unfold pathWave waveVec
    rw [zero_smul,NormedSpace.exp_zero]
    by_cases h : k ≤ L
    · rw [dif_pos h]
      change (Pi.single (0 : Fin (L+1)) (1:ℝ) : Fin (L+1) → ℝ) ⟨k,Nat.lt_succ_of_le h⟩=_
      by_cases hk : k=0
      · subst hk
        rw [if_pos rfl]
        exact Pi.single_eq_same _ _
      · rw [if_neg hk]
        exact Pi.single_eq_of_ne (fun h' => hk (congrArg Fin.val h')) _
    · rw [dif_neg h,if_neg (by omega)]
  deriv τ k hk := by
    have hv := (hasDerivAt_pi.mp (waveVec_deriv L τ)) ⟨k,Nat.lt_succ_of_le hk⟩
    have e : (fun r => pathWave L r k)=fun r => waveVec L r ⟨k,Nat.lt_succ_of_le hk⟩ :=
      funext fun r => dif_pos hk
    rw [e,←mulVec_wave L τ k hk]
    exact hv

end Existence

#print axioms IsPathWave.tail_mass
#print axioms isPathWave_pathWave
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
