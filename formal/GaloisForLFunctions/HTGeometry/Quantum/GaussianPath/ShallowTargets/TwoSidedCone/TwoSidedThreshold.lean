import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.TwoSidedCount

/-!
# No unitary of spread r+1 fits the evolution once K t^(r+1) is large

Put R = r+1 and p = 2r+3. Call a site s good when the terms of -H meeting the
sites within p steps of s, and those meeting the sites within p steps of
y = s+2R, are within ε_r of the path of 2R bonds σ¹σ⁰ from s to y. For
t ≤ t_r the two truncated probes of a good site have active parts at s+R of
size a ≤ 2(2(2r+3))^R c and commutator at least c², c = t^R/R!, so one of the
reflections V σ⁰_s V*, V σ¹_y V* moves by τ = c/(32 (2(2r+3))^R) under any
unitary V of spread R within 2/5 of exp(-itH). Taking ⌈c_r/t^R⌉ good sites,

  if 2 c_r ≤ #(good sites at pairwise distance ≥ 6r+11) · t^R, t ≤ t_r,
  then every unitary V of spread R has ‖exp(-itH) - zV‖ > 2/5 for all phases z.

Against the one-sided floor (t^(R+1) in place of t^R), each unit of spread
now extends the dates of a fit only to K^(-1/R).
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- Tolerance of a good site. -/
def twoEps (r : ℕ) : ℝ := 1/(32*((r:ℝ)+1)*(2*(2*(r:ℝ)+3))^(2*r+2))

/-- Number of good sites used, in units of t^(-(r+1)). -/
def twoCount (r : ℕ) : ℝ := 1120*(2*(2*(r:ℝ)+3))^(r+1)*((r+1).factorial:ℝ)

/-- Largest date covered. -/
def twoTime (r : ℕ) : ℝ :=
  1/(24*(2*(2*(r:ℝ)+3))^(2*r+4)*((r+1).factorial:ℝ)^2+
    100*twoCount r^2*(2*(2*(r:ℝ)+3))^(2*r+4)+1)

theorem twoEps_pos (r : ℕ) : 0 < twoEps r := by
  unfold twoEps
  positivity

theorem twoCount_pos (r : ℕ) : 0 < twoCount r := by
  unfold twoCount
  positivity

theorem twoTime_pos (r : ℕ) : 0 < twoTime r := by
  have := twoCount_pos r
  unfold twoTime
  positivity

/-- **Two-sided spread floor.** -/
theorem two_sided_floor (u : PathShell n) (r : ℕ) {t : ℝ} (ht : 0 < t) (ht₀ : t ≤ twoTime r)
    (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' → s.val+(6*r+11) ≤ s'.val ∨ s'.val+(6*r+11) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+2*r+2 ≤ n+1)
    (hgx : ∀ s ∈ G, ‖coreHamiltonian (-u) s (2*r+3)-pathChain (shift s) (2*r+1)‖ ≤ twoEps r)
    (hgy : ∀ s ∈ G,
      ‖coreHamiltonian (-u) (shift s (2*r+2)) (2*r+3)-pathChain (shift s) (2*r+1)‖ ≤ twoEps r)
    (hcard : 2*twoCount r ≤ (G.card:ℝ)*t^(r+1))
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread (r+1) V) {z : ℂ}
    (hz : ‖z‖=1) : 2/5 < ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A,hA⟩ : ∃ A : ℝ, A=((r+1).factorial:ℝ) := ⟨_,rfl⟩
  obtain ⟨m0,hm0⟩ : ∃ m0 : ℝ, m0=2*(r:ℝ)+3 := ⟨_,rfl⟩
  obtain ⟨Q0,hQ0⟩ : ∃ Q0 : ℝ, Q0=(2*m0)^(r+1) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℝ, F=(2*m0)^(2*r+4) := ⟨_,rfl⟩
  obtain ⟨c₁,hc₁⟩ : ∃ c₁ : ℝ, c₁=twoCount r := ⟨_,rfl⟩
  obtain ⟨ε,hε⟩ : ∃ ε : ℝ, ε=twoEps r := ⟨_,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x=t^(r+1) := ⟨_,rfl⟩
  have hR0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast Nat.factorial_pos (r+1)
  have h2m0 : 1 ≤ 2*m0 := by
    rw [hm0]
    linarith only [hR0]
  have hQ01 : 1 ≤ Q0 := by
    rw [hQ0]
    exact one_le_pow₀ h2m0
  have hFQ : F=Q0^2*(2*m0)^2 := by
    rw [hF,hQ0]
    ring
  have hF1 : 1 ≤ F := by
    rw [hF]
    exact one_le_pow₀ h2m0
  have hc₁d : c₁=1120*Q0*A := by rw [hc₁,twoCount,hA,hQ0,hm0]
  have hc₁1 : 1 ≤ c₁ := by
    rw [hc₁d]
    nlinarith only [hQ01,hA1]
  -- the date is small
  have hD : t*(24*F*A^2+100*c₁^2*F+1) ≤ 1 := by
    have h := ht₀
    rw [twoTime,←hc₁,←hA,←hm0,←hF] at h
    rwa [le_div_iff₀ (by positivity)] at h
  have ht1 : t ≤ 1 := by
    have h : 0 ≤ t*(24*F*A^2+100*c₁^2*F) := by positivity
    linarith only [hD,h]
  have htA : t*(24*F*A^2) ≤ 1 := by
    have h : 0 ≤ t*(100*c₁^2*F+1) := by positivity
    linarith only [hD,h]
  have htF : t*(100*c₁^2*F) ≤ 1 := by
    have h : 0 ≤ t*(24*F*A^2+1) := by positivity
    linarith only [hD,h]
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact pow_le_one₀ ht.le ht1
  -- the tolerance
  have hεpos : 0 < ε := by
    rw [hε]
    exact twoEps_pos r
  have hεeq : 32*((r:ℝ)+1)*(2*m0)^(2*r+2)*ε=1 := by
    rw [hε,twoEps,hm0]
    field_simp
  have hε1 : ε ≤ 1 := by
    have h2 : (1:ℝ) ≤ (2*m0)^(2*r+2) := one_le_pow₀ h2m0
    have h3 : (2*m0)^(2*r+2)*ε ≤ 32*((r:ℝ)+1)*((2*m0)^(2*r+2)*ε) := by
      have h4 : 0 ≤ (2*m0)^(2*r+2)*ε := by positivity
      nlinarith only [h4,hR0]
    have h5 := mul_le_mul_of_nonneg_right h2 hεpos.le
    linarith only [h3,h5,hεeq]
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M=2*(r:ℝ)+2+ε := ⟨_,rfl⟩
  have hM0 : 0 ≤ M := by linarith only [hM,hR0,hεpos]
  have hMm : M ≤ m0 := by linarith only [hM,hm0,hε1]
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c=t^(r+1)/((r+1).factorial:ℝ) := ⟨_,rfl⟩
  have hcx : c*A=x := by
    rw [hc,hx,hA]
    field_simp
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  -- the signal of a good site is at least c²
  have hexp : c^2 ≤ c^2*(2^(2*r+3)-8*(((r:ℝ)+1)*(2*M)^(r+1)*(2*ε))*(2*(2*M)^(r+1)))-
      4*c*(2*(2*M)^(r+1))*(2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)))-
      2*(2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)))^2 := by
    obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q=(2*M)^(r+1) := ⟨_,rfl⟩
    obtain ⟨e,he⟩ : ∃ e : ℝ, e=2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)) := ⟨_,rfl⟩
    rw [←hQ,←he]
    have hQ0' : 0 ≤ Q := by
      rw [hQ]
      positivity
    have hQQ : Q ≤ Q0 := by
      rw [hQ,hQ0]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hMm]) _
    have hQ0sq : Q0^2=(2*m0)^(2*r+2) := by
      rw [hQ0]
      ring
    have hdg : 8*(((r:ℝ)+1)*Q*(2*ε))*(2*Q) ≤ 1 := by
      have h1 : Q*Q ≤ Q0^2 := by nlinarith only [hQQ,hQ0']
      have h3 : 32*((r:ℝ)+1)*(Q*Q)*ε ≤ 32*((r:ℝ)+1)*Q0^2*ε := by
        have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 32*((r:ℝ)+1))
        nlinarith only [h4,hεpos]
      rw [hQ0sq] at h3
      nlinarith only [h3,hεeq]
    have h8 : (8:ℝ) ≤ 2^(2*r+3) := by
      have e1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3 ≤ 2*r+3 by omega)
      norm_num at e1
      exact e1
    have heb : e ≤ 2*(Q0*(2*m0))*(x*t) := by
      have h1 : (2*M*t)^(r+2)=Q*(2*M)*(x*t) := by
        rw [hQ,hx]
        ring
      have h2 : Q*(2*M) ≤ Q0*(2*m0) :=
        mul_le_mul hQQ (by linarith only [hMm]) (by linarith only [hM0]) (by linarith only [hQ01])
      have h3 : (2*M*t)^(r+2)/((r+2).factorial:ℝ) ≤ (2*M*t)^(r+2) :=
        div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (r+2))
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ x*t)
      rw [he]
      linarith only [h1,h3,h4]
    have he0 : 0 ≤ e := by
      rw [he]
      positivity
    have hcxle : c ≤ x := by nlinarith only [hcx,hA1,hc0]
    have k1 : 4*c*(2*Q)*e ≤ 16*F*(x^2*t) := by
      have h1 : c*Q ≤ x*Q0 := mul_le_mul hcxle hQQ hQ0' hx0.le
      have h2 : c*Q*e ≤ x*Q0*(2*(Q0*(2*m0))*(x*t)) := mul_le_mul h1 heb he0 (by positivity)
      have h5 : Q0^2*(2*m0) ≤ Q0^2*(2*m0)^2 := by
        have h6 := mul_le_mul_of_nonneg_left h2m0 (by positivity : (0:ℝ) ≤ Q0^2*(2*m0))
        nlinarith only [h6]
      have h7 : x*Q0*(2*(Q0*(2*m0))*(x*t))=2*(Q0^2*(2*m0))*(x^2*t) := by ring
      have h8 : 0 ≤ x^2*t := by positivity
      have h9 := mul_le_mul_of_nonneg_right h5 h8
      rw [hFQ]
      nlinarith only [h2,h7,h9]
    have k2 : 2*e^2 ≤ 8*F*(x^2*t) := by
      have h1 : e^2 ≤ (2*(Q0*(2*m0))*(x*t))^2 := pow_le_pow_left₀ he0 heb 2
      have h2 : (2*(Q0*(2*m0))*(x*t))^2=4*F*(x^2*t)*t := by
        rw [hFQ]
        ring
      have h3 : 4*F*(x^2*t)*t ≤ 4*F*(x^2*t) := by
        have h4 : 0 ≤ 4*F*(x^2*t) := by positivity
        nlinarith only [h4,ht1]
      linarith only [h1,h2,h3]
    have k3 : 24*F*(x^2*t) ≤ c^2 := by
      rw [←hcx]
      have e1 : 24*F*((c*A)^2*t)=c^2*(t*(24*F*A^2)) := by ring
      rw [e1]
      nlinarith only [htA,sq_nonneg c]
    nlinarith only [hdg,h8,k1,k2,k3,sq_nonneg c]
  have hsig : ∀ s ∈ G, c^2 ≤
      ‖siteActive (shift s (r+1)) (localProbe (-u) s 0 (2*r+3) t)*
          siteActive (shift s (r+1)) (localProbe (-u) (shift s (2*r+2)) 1 (2*r+3) t)-
        siteActive (shift s (r+1)) (localProbe (-u) (shift s (2*r+2)) 1 (2*r+3) t)*
          siteActive (shift s (r+1)) (localProbe (-u) s 0 (2*r+3) t)‖ := fun s hs => by
    have h := two_sided_signal (-u) s (2*r+3) r (by omega) (hend s hs) ht.le hM
      (by rw [hε]; exact hgx s hs) (by rw [hε]; exact hgy s hs)
    rw [←hc] at h
    exact hexp.trans h
  -- the move of one good site
  obtain ⟨τ,hτ⟩ : ∃ τ : ℝ, τ=c/(32*Q0) := ⟨_,rfl⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    positivity
  have hτQ : 32*Q0*τ=c := by
    rw [hτ]
    field_simp
  have ha : 2*((2*M*t)^(r+1)/((r+1).factorial:ℝ)) ≤ 2*Q0*c := by
    have h1 : (2*M*t)^(r+1)/((r+1).factorial:ℝ)=(2*M)^(r+1)*c := by
      rw [hc]
      ring
    have h2 : (2*M)^(r+1) ≤ Q0 := by
      rw [hQ0]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hMm]) _
    rw [h1]
    nlinarith only [h2,hc0]
  have hτsig : 8*τ*(2*((2*M*t)^(r+1)/((r+1).factorial:ℝ))+τ) ≤ c^2 := by
    have h1 : 8*τ*(2*((2*M*t)^(r+1)/((r+1).factorial:ℝ))+τ) ≤ 8*τ*(2*Q0*c+τ) := by
      nlinarith only [ha,hτ0]
    have h2 : τ ≤ c/32 := by
      rw [hτ]
      exact div_le_div_of_nonneg_left hc0 (by norm_num) (by linarith only [hQ01])
    have h3 := mul_le_mul_of_nonneg_left h2 hτ0
    have h4 : 16*Q0*τ*c=c^2/2 := by
      have h5 : 16*Q0*τ*c=(32*Q0*τ)*c/2 := by ring
      rw [h5,hτQ]
      ring
    nlinarith only [h1,h3,h4,hc0]
  -- the number of sites used
  obtain ⟨N,hN⟩ : ∃ N : ℕ, N=⌈c₁/x⌉₊ := ⟨_,rfl⟩
  have hN1 : c₁/x ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have hN2 : (N:ℝ) < c₁/x+1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one (by positivity)
  have hNx1 : c₁ ≤ N*x := by rwa [div_le_iff₀ hx0] at hN1
  have hNx2 : N*x ≤ 2*c₁ := by
    have h : (N:ℝ)*x < (c₁/x+1)*x := mul_lt_mul_of_pos_right hN2 hx0
    rw [add_mul,div_mul_cancel₀ _ hx0.ne',one_mul] at h
    linarith only [h,hx1,hc₁1]
  have hNG : N ≤ G.card := by
    rw [←hx,←hc₁] at hcard
    have h : (N:ℝ)*x ≤ (G.card:ℝ)*x := by linarith only [hcard,hNx2]
    exact_mod_cast le_of_mul_le_mul_right h hx0
  obtain ⟨G',hG'G,hG'card⟩ := Finset.exists_subset_card_eq hNG
  -- truncation errors
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : ℝ, e₀=2*(2*M*t)^(2*r+3) := ⟨_,rfl⟩
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    positivity
  have he₀F : e₀ ≤ 2*F*(x^2*t) := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*M*t)
      (mul_le_mul_of_nonneg_right (by linarith only [hMm] : 2*M ≤ 2*m0) ht.le) (2*r+3)
    have e1 : (2*m0*t)^(2*r+3)=(2*m0)^(2*r+3)*(x^2*t) := by
      rw [hx]
      ring
    have e2 : (2*m0)^(2*r+3) ≤ F := by
      rw [hF]
      exact pow_le_pow_right₀ h2m0 (by omega)
    have h2 := mul_le_mul_of_nonneg_right e2 (by positivity : (0:ℝ) ≤ x^2*t)
    rw [he₀]
    linarith only [h,e1,h2]
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hFt : c₁^2*F*t ≤ 1/100 := by linarith only [htF]
  have h1 : (N:ℝ)*e₀ ≤ N*(2*F*(x^2*t)) := mul_le_mul_of_nonneg_left he₀F hN0
  have hNa : (N:ℝ)*e₀ ≤ 4/100 := by
    have h2 : (2*F*t*x)*(N*x) ≤ (2*F*t*x)*(2*c₁) :=
      mul_le_mul_of_nonneg_left hNx2 (by positivity)
    have h3 : (2*F*t*(2*c₁))*x ≤ (2*F*t*(2*c₁))*1 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h4 : (c₁*F*t)*1 ≤ (c₁*F*t)*c₁ := mul_le_mul_of_nonneg_left hc₁1 (by positivity)
    linarith only [h1,h2,h3,h4,hFt]
  have hNb : (N:ℝ)*(N*e₀) ≤ 8/100 := by
    have h5 : (N:ℝ)*(N*e₀) ≤ N*(N*(2*F*(x^2*t))) := mul_le_mul_of_nonneg_left h1 hN0
    have h6 : (N*x)*(N*x) ≤ (2*c₁)*(2*c₁) :=
      mul_le_mul hNx2 hNx2 (by positivity) (by positivity)
    have h7 : (2*F*t)*((N*x)*(N*x)) ≤ (2*F*t)*((2*c₁)*(2*c₁)) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith only [h5,h7,hFt]
  have hsmall : e₀ ≤ 1/5 := by
    have h9 : (2*F*t)*x^2 ≤ (2*F*t)*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) (by positivity)
    have h10 : (F*t)*1 ≤ (F*t)*c₁^2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hc₁1) (by positivity)
    linarith only [he₀F,h9,h10,hFt]
  have herr : 8*((N:ℝ)*e₀)+2*((N:ℝ)*e₀)*(2*(N:ℝ)+(N:ℝ)*e₀) ≤ 1 := by
    have h8 : ((N:ℝ)*e₀)*((N:ℝ)*e₀) ≤ (4/100)*(4/100) :=
      mul_le_mul hNa hNa (by positivity) (by norm_num)
    linarith only [hNa,hNb,h8]
  -- the count
  have hcore (v : Fin (n+2)) (s : Fin (n+2))
      (hv : ‖coreHamiltonian (-u) v (2*r+3)-pathChain (shift s) (2*r+1)‖ ≤ ε) :
      ‖coreHamiltonian (-u) v (2*r+3)‖ ≤ M := by
    have h := norm_add_le (pathChain (shift s) (2*r+1))
      (coreHamiltonian (-u) v (2*r+3)-pathChain (shift s) (2*r+1))
    rw [add_sub_cancel] at h
    have h2 := norm_pathChain_le (x := shift s) (R := 2*r+1)
    push_cast at h2
    linarith only [h,h2,hv,hM]
  have hmain := two_sided_fit_count u (r := r) (p := 2*r+3) (M := M) (τ := τ) (by omega) ht.le
    le_rfl G' (fun s hs s' hs' hne => by
      have := hsep s (hG'G hs) s' (hG'G hs') hne
      omega)
    (fun s hs => hend s (hG'G hs))
    (fun s hs => hcore s s (by rw [hε]; exact hgx s (hG'G hs)))
    (fun s hs => hcore _ s (by rw [hε]; exact hgy s (hG'G hs)))
    (fun s hs => hτsig.trans (hsig s (hG'G hs)))
    (by
      rw [←he₀]
      exact hsmall)
    (by
      rw [hG'card,←he₀]
      exact herr) hV hspread hz hcon
  rw [hG'card] at hmain
  have h14 : (1-(2/5:ℝ)^2/2)=23/25 := by norm_num
  rw [h14] at hmain
  have hNτ : 35 ≤ (N:ℝ)*τ := by
    have h1 : (N*τ)*(32*Q0*A)=N*x := by
      rw [←hcx,←hτQ]
      ring
    have h2 : 35*(32*Q0*A) ≤ (N*τ)*(32*Q0*A) := by
      rw [h1]
      nlinarith only [hNx1,hc₁d]
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hpi : π^2 < 10 := by nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  nlinarith only [hmain,hNτ,hpi]

#print axioms two_sided_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
