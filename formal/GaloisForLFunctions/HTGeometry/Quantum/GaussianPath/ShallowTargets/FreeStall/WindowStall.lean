import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.FreeStall.WindowTaylor

/-!
# One free window: a fit of spread four moves a frame vector by t³/120

Let x_i = s+i, i ≤ 6, be a window, f_k its frontier words, g_k the partners,
a = ∑_{j<6} f_j f_{j+1} and T y = e^{-ta} y e^{ta}. For a unitary V of spread 4
put X_j = V f_j V* and Y_k = V g_k V*, and suppose

  ‖X_j - T f_j‖ ≤ μ (j = 0, 1),   ‖Y_k - T g_k‖ ≤ μ (k = 5, 6).

By the Taylor expansion X_j and Y_k are within η = μ + 864t⁴ of the combinations
∑_l tay_j(2t)_l f_l and ∑_l tay_k(2t)_l g_l. Their coefficients along the frames are
real, vanish outside the band of width 4, and each pairing ∑_l ⟨f_l, X_j⟩⟨g_l, Y_k⟩
is at most 8η² (X_j and Y_k commute). The stall inequality then gives
(2t)⁶ ≤ 72(59η² + 48ηt³), hence for 0 ≤ t ≤ 10⁻⁵

  t³/120 ≤ μ.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
open LocalPatches SpanningDensity.BondTransfer UntouchedSites
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegWindowStall (K : ℕ) : CStarAlgebra (Reg K) where
variable {K : ℕ}

section Norms
variable (x : ℕ → Fin K)

theorem norm_frontier (k : ℕ) : ‖frontier x k‖=1 :=
  CStarRing.norm_of_mem_unitary (frontier_mem_unitary x k)

theorem norm_parity : ‖parity x‖=1 := CStarRing.norm_of_mem_unitary (parity_mem_unitary x)

theorem norm_partner_le (k : ℕ) : ‖partner x k‖ ≤ 1 := by
  rw [partner,norm_smul,Complex.norm_I,one_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_parity,norm_frontier,one_mul]

/-- The partner of a combination of frontier words. -/
theorem partner_combo (v : ℕ → ℝ) :
    Complex.I • (parity x*combo 6 (frontier x) v)=combo 6 (partner x) v := by
  rw [combo,combo,mul_sum,smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm,smul_comm]
  rfl

end Norms

section Coefficients
variable {x : ℕ → Fin K} (hx : ∀ i j, i ≤ 5+1 → j ≤ 5+1 → x i=x j → i=j)
include hx

theorem coef_frontier_combo {l : ℕ} (hl : l ≤ 6) (v : ℕ → ℝ) :
    coef (frontier x l) (combo 6 (frontier x) v)=v l := by
  rw [combo,coef_sum,sum_congr rfl fun m hm => by
    rw [coef_rsmul,frontier_coef hx hl (Nat.lt_succ_iff.mp (mem_range.mp hm))]]
  have h : l < 6+1 := by omega
  simp [mul_ite,h]

theorem coef_partner_combo {l : ℕ} (hl : l ≤ 6) (v : ℕ → ℝ) :
    coef (partner x l) (combo 6 (partner x) v)=v l := by
  rw [combo,coef_sum,sum_congr rfl fun m hm => by
    rw [coef_rsmul,partner_coef hx hl (Nat.lt_succ_iff.mp (mem_range.mp hm))]]
  have h : l < 6+1 := by omega
  simp [mul_ite,h]

/-- A matrix near a combination of frontier words has nearby real coefficients. -/
theorem dev_frontier {X : Reg K} {v : ℕ → ℝ} {η : ℝ} (hX : ‖X-combo 6 (frontier x) v‖ ≤ η)
    {l : ℕ} (hl : l ≤ 6) : |(coef (frontier x l) X).re-v l| ≤ η := by
  have e : coef (frontier x l) X=v l+coef (frontier x l) (X-combo 6 (frontier x) v) := by
    rw [coef_sub,coef_frontier_combo hx hl]
    ring
  rw [e,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_coef_le _ _).trans ?_)
  rw [norm_frontier,one_mul]
  exact hX

theorem dev_partner {Y : Reg K} {v : ℕ → ℝ} {η : ℝ} (hY : ‖Y-combo 6 (partner x) v‖ ≤ η)
    {l : ℕ} (hl : l ≤ 6) : |(coef (partner x l) Y).re-v l| ≤ η := by
  have e : coef (partner x l) Y=v l+coef (partner x l) (Y-combo 6 (partner x) v) := by
    rw [coef_sub,coef_partner_combo hx hl]
    ring
  rw [e,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_coef_le _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_right (norm_partner_le x l) (norm_nonneg _)).trans
    (by rw [one_mul]; exact hY)

/-- **Pairing of a frontier image with a partner image.** -/
theorem window_pair {V : Reg K} (hVu : V ∈ unitary (Reg K)) {j k : ℕ} (hj : j ≤ 6) (hk : k ≤ 6)
    (hjk : j ≠ k) {u v : ℕ → ℝ} {η : ℝ}
    (hX : ‖V*frontier x j*star V-combo 6 (frontier x) u‖ ≤ η)
    (hY : ‖V*partner x k*star V-combo 6 (partner x) v‖ ≤ η) :
    |∑ l ∈ range 7, (coef (frontier x l) (V*frontier x j*star V)).re*
      (coef (partner x l) (V*partner x k*star V)).re| ≤ 8*η^2 := by
  obtain ⟨X,hXd⟩ : ∃ X : Reg K, X=V*frontier x j*star V := ⟨_,rfl⟩
  obtain ⟨Y,hYd⟩ : ∃ Y : Reg K, Y=V*partner x k*star V := ⟨_,rfl⟩
  rw [← hXd] at hX ⊢
  rw [← hYd] at hY ⊢
  have hXh : X.IsHermitian := by
    rw [hXd]
    exact isHermitian_mul_mul_conjTranspose V (frontier_isHermitian hx hj)
  have hYh : Y.IsHermitian := by
    rw [hYd]
    exact isHermitian_mul_mul_conjTranspose V (partner_isHermitian' hx hk)
  have hsV : star V*V=1 := Unitary.star_mul_self_of_mem hVu
  have hXY : X*Y=Y*X := by
    have hc := (frontier_comm_partner hx hj hk hjk).eq
    have e1 : X*Y=V*(frontier x j*partner x k)*star V := by
      rw [hXd,hYd,show V*frontier x j*star V*(V*partner x k*star V)=
        V*frontier x j*(star V*V)*partner x k*star V by noncomm_ring,hsV,mul_one,
        mul_assoc V (frontier x j)]
    have e2 : Y*X=V*(partner x k*frontier x j)*star V := by
      rw [hXd,hYd,show V*partner x k*star V*(V*frontier x j*star V)=
        V*partner x k*(star V*V)*frontier x j*star V by noncomm_ring,hsV,mul_one,
        mul_assoc V (partner x k)]
    rw [e1,e2,hc]
  have hcX : combo 6 (frontier x) u=∑ l ∈ range (6+1), ((u l:ℝ):ℂ) • frontier x l :=
    sum_congr rfl fun l _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hcY : combo 6 (partner x) v=
      ∑ l ∈ range (6+1), ((v l:ℝ):ℂ) • (Complex.I • (parity x*frontier x l)) :=
    sum_congr rfl fun l _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hb := pairing_bound (L := 6) (parity_sq x) (norm_parity x).le
    (fun l hl => parity_anti hx hl) (fun l _ => (norm_frontier x l).le)
    (fun l m hl hm => frontier_coef hx hl hm) (fun l => ((u l:ℝ):ℂ)) (fun l => ((v l:ℝ):ℂ))
    (X := X) (Y := Y) (Z := X-combo 6 (frontier x) u) (W := Y-combo 6 (partner x) v)
    (by rw [hcX]; abel) (by rw [hcY]; abel) hXY
  have hr : ∑ l ∈ range (6+1), coef (frontier x l) X*coef (Complex.I • (parity x*frontier x l)) Y=
      ((∑ l ∈ range 7, (coef (frontier x l) X).re*(coef (partner x l) Y).re : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ 6 := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h1 : coef (frontier x l) X=((coef (frontier x l) X).re : ℂ) :=
      Complex.ext (by simp) (by simp [coef_im_eq_zero (frontier_isHermitian hx hl') hXh])
    have h2 : coef (partner x l) Y=((coef (partner x l) Y).re : ℂ) :=
      Complex.ext (by simp) (by simp [coef_im_eq_zero (partner_isHermitian' hx hl') hYh])
    rw [← h1,← h2]
    rfl
  rw [hr,Complex.norm_real,Real.norm_eq_abs] at hb
  have hη : 0 ≤ η := (norm_nonneg _).trans hX
  have hZW := mul_le_mul hX hY (norm_nonneg _) hη
  have e8 : ((6:ℕ):ℝ)+2=8 := by norm_num
  rw [e8] at hb
  calc _ ≤ 8*(‖X-combo 6 (frontier x) u‖*‖Y-combo 6 (partner x) v‖) := hb
    _ ≤ 8*(η*η) := mul_le_mul_of_nonneg_left hZW (by norm_num)
    _ = 8*η^2 := by ring

end Coefficients

/-- **One free window.** A unitary V of spread 4 that moves the frontier words
f_0, f_1 and the partners g_5, g_6 of a window by at most μ against the
window evolution has t³/120 ≤ μ, for 0 ≤ t ≤ 10⁻⁵. -/
theorem window_stall {n : ℕ} {s : Fin (n+2)} (hs : s.val+6 ≤ n+1) {V : Reg (n+2)}
    (hVu : V ∈ unitary (Reg (n+2))) (hV : HasSpread 4 V) {t μ : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1/100000)
    (h0 : ‖V*frontier (shift s) 0*star V-
      transported (hopGen 6 (frontier (shift s))) t (frontier (shift s) 0)‖ ≤ μ)
    (h1 : ‖V*frontier (shift s) 1*star V-
      transported (hopGen 6 (frontier (shift s))) t (frontier (shift s) 1)‖ ≤ μ)
    (h5 : ‖V*partner (shift s) 5*star V-
      transported (hopGen 6 (frontier (shift s))) t (partner (shift s) 5)‖ ≤ μ)
    (h6 : ‖V*partner (shift s) 6*star V-
      transported (hopGen 6 (frontier (shift s))) t (partner (shift s) 6)‖ ≤ μ) :
    t^3/120 ≤ μ := by
  have hx : ∀ i j, i ≤ 5+1 → j ≤ 5+1 → shift s i=shift s j → i=j := shift_injOn (by omega)
  have hf : IsMajoranaFamily 6 (frontier (shift s)) := frontier_isMajorana hx
  have ha := hopGen_skew hf fun k hk => (frontier_isHermitian hx hk).eq
  have han : ‖hopGen 6 (frontier (shift s))‖ ≤ 6 :=
    (norm_hopGen_le fun k _ => (norm_frontier _ k).le).trans (by norm_num)
  have hQa := parity_comm_hopGen hx
  -- the Taylor polynomials of the four observables
  have T0 : ‖transported (hopGen 6 (frontier (shift s))) t (frontier (shift s) 0)-
      combo 6 (frontier (shift s)) (tay0 (2*t))‖ ≤ 864*t^4 := by
    rw [← taylor_zero hf t]
    exact taylor_remainder ha han (norm_frontier _ 0).le ht0
  have T1 : ‖transported (hopGen 6 (frontier (shift s))) t (frontier (shift s) 1)-
      combo 6 (frontier (shift s)) (tay1 (2*t))‖ ≤ 864*t^4 := by
    rw [← taylor_one hf t]
    exact taylor_remainder ha han (norm_frontier _ 1).le ht0
  have T5 : ‖transported (hopGen 6 (frontier (shift s))) t (partner (shift s) 5)-
      combo 6 (partner (shift s)) (tay5 (2*t))‖ ≤ 864*t^4 := by
    rw [← partner_combo,← taylor_five hf t,← taylor_partner hQa]
    exact taylor_remainder ha han (norm_partner_le _ 5) ht0
  have T6 : ‖transported (hopGen 6 (frontier (shift s))) t (partner (shift s) 6)-
      combo 6 (partner (shift s)) (tay6 (2*t))‖ ≤ 864*t^4 := by
    rw [← partner_combo,← taylor_six hf t,← taylor_partner hQa]
    exact taylor_remainder ha han (norm_partner_le _ 6) ht0
  have Z0 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h0 T0)
  have Z1 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 T1)
  have W5 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 T5)
  have W6 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h6 T6)
  -- the stall inequality for the coefficients
  have key := stall_core (s := 2*t) (η := μ+864*t^4) (ε := 8*(μ+864*t^4)^2) (by positivity)
    (by nlinarith only [ht0,ht])
    (fun l => (coef (frontier (shift s) l) (V*frontier (shift s) 0*star V)).re)
    (fun l => (coef (frontier (shift s) l) (V*frontier (shift s) 1*star V)).re)
    (fun l => (coef (partner (shift s) l) (V*partner (shift s) 5*star V)).re)
    (fun l => (coef (partner (shift s) l) (V*partner (shift s) 6*star V)).re)
    (by show (coef _ _).re=0; rw [band_frontier hs hV (j := 0) (l := 5) (by norm_num) (by norm_num),Complex.zero_re])
    (by show (coef _ _).re=0; rw [band_frontier hs hV (j := 0) (l := 6) (by norm_num) (by norm_num),Complex.zero_re])
    (by show (coef _ _).re=0; rw [band_frontier hs hV (j := 1) (l := 6) (by norm_num) (by norm_num),Complex.zero_re])
    (by show (coef _ _).re=0; rw [band_partner hs hV (k := 5) (l := 0) (by norm_num) (by norm_num),Complex.zero_re])
    (by show (coef _ _).re=0; rw [band_partner hs hV (k := 6) (l := 0) (by norm_num) (by norm_num),Complex.zero_re])
    (by show (coef _ _).re=0; rw [band_partner hs hV (k := 6) (l := 1) (by norm_num) (by norm_num),Complex.zero_re])
    (fun l hl => dev_frontier hx Z0 hl) (fun l hl => dev_frontier hx Z1 hl)
    (fun l hl => dev_partner hx W5 hl) (fun l hl => dev_partner hx W6 hl)
    (window_pair hx hVu (by norm_num) (by norm_num) (by norm_num) Z0 W5)
    (window_pair hx hVu (by norm_num) (by norm_num) (by norm_num) Z1 W5)
    (window_pair hx hVu (by norm_num) (by norm_num) (by norm_num) Z1 W6)
    (window_pair hx hVu (by norm_num) (by norm_num) (by norm_num) Z0 W6)
  -- (2t)⁶ ≤ 72(59η² + 48ηt³) forces η ≥ 4t³/225
  have hμ : 0 ≤ μ := (norm_nonneg _).trans h0
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le ht0 with h | htpos
  · subst h
    norm_num at hlt
    linarith only [hlt,hμ]
  obtain ⟨η,hηd⟩ : ∃ η : ℝ, η=μ+864*t^4 := ⟨_,rfl⟩
  rw [← hηd] at key
  have ht3 : 0 < t^3 := by positivity
  have hη0 : 0 ≤ η := by rw [hηd]; positivity
  have h864 : 864*t^4 ≤ 864/100000*t^3 := by
    have e : t^4=t*t^3 := by ring
    rw [e]
    nlinarith only [ht,ht3]
  have hηle : η ≤ (1/120+864/100000)*t^3 := by rw [hηd]; linarith only [hlt,h864]
  have q1 : η^2 ≤ ((1/120+864/100000)*t^3)^2 := pow_le_pow_left₀ hη0 hηle 2
  have q2 : η*t^3 ≤ (1/120+864/100000)*t^3*t^3 := mul_le_mul_of_nonneg_right hηle ht3.le
  have e6 : (2*t)^6=64*(t^3*t^3) := by ring
  have e3 : 6*η*(2*t)^3=48*(η*t^3) := by ring
  have e2 : ((1/120+864/100000)*t^3)^2=(1/120+864/100000)^2*(t^3*t^3) := by ring
  have e1 : (1/120+864/100000)*t^3*t^3=(1/120+864/100000)*(t^3*t^3) := by ring
  rw [e6,e3] at key
  rw [e2] at q1
  rw [e1] at q2
  have h66 : 0 < t^3*t^3 := mul_pos ht3 ht3
  nlinarith only [key,q1,q2,h66]

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
