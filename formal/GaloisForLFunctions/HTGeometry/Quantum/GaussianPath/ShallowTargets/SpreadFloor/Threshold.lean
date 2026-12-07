import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.LocalMoves

/-!
# No unitary of spread R fits the evolution once K t^(R+1) is large

Fix R and put p = 2R+3. A site s is good for the chain H when the terms of
-H meeting the sites within p steps of s are within ε_R of the path of bonds
σ¹_{s+j} σ⁰_{s+j+1}, j ≤ R. For t ≤ t_R each good site moves its reflection
by at least t^(R+1)/(2(R+1)!) under any unitary of spread R within 2/5 of
exp(-itH), and moves on disjoint windows add up to at most 3π²/(1-ρ²/2).
Taking ⌈70(R+1)!/t^(R+1)⌉ good sites, whose truncation errors sum to O(t):

  if 140 (R+1)! ≤ #(good sites at pairwise distance ≥ 4R+9) · t^(R+1), t ≤ t_R,
  then every unitary V of spread R has ‖exp(-itH) - zV‖ > 2/5 for all phases z.

With a positive density of good sites the dates at which unitaries of spread
R fit the evolution end at t ≍ K^(-1/(R+1)).
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- Tolerance of a good site. -/
def spreadEps (R : ℕ) : ℝ := 1/(2*((R:ℝ)+1)*(2*((R:ℝ)+2))^(R+1))

/-- Number of good sites used, in units of t^(-(R+1)). -/
def spreadCount (R : ℕ) : ℝ := 70*((R+1).factorial:ℝ)

/-- Largest date covered. -/
def spreadTime (R : ℕ) : ℝ :=
  1/(2*((R+1).factorial:ℝ)*(2*((R:ℝ)+2))^(R+2)+100*spreadCount R^2*(2*((R:ℝ)+2))^(2*R+3)+1)

theorem spreadEps_pos (R : ℕ) : 0 < spreadEps R := by
  unfold spreadEps
  positivity

theorem spreadCount_pos (R : ℕ) : 0 < spreadCount R := by
  unfold spreadCount
  positivity

theorem spreadTime_pos (R : ℕ) : 0 < spreadTime R := by
  have := spreadCount_pos R
  unfold spreadTime
  positivity

/-- The signal of one good site is at least half its leading term. -/
private theorem tau_ge {R : ℕ} {t M ε A E x : ℝ} (ht : 0 ≤ t) (hM0 : 0 ≤ M)
    (hM : M ≤ (R:ℝ)+2) (hA : A=((R+1).factorial:ℝ)) (hE : E=(2*((R:ℝ)+2))^(R+2))
    (hx : x=t^(R+1)) (hfac : 2*((R:ℝ)+1)*(2*M)^(R+1)*ε ≤ 1) (htE : t*(2*A*E) ≤ 1) :
    x/(2*A) ≤ x/A*(2^(R+1)-2*((R:ℝ)+1)*(2*M)^(R+1)*ε)-
      (2*M*t)^(R+2)/((R+2).factorial:ℝ) := by
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have h2 : (2:ℝ) ≤ 2^(R+1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ R+1 by omega)
    rwa [pow_one] at h
  have h1 : x/A*1 ≤ x/A*(2^(R+1)-2*((R:ℝ)+1)*(2*M)^(R+1)*ε) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2,hfac]) (by positivity)
  have hf1 : (1:ℝ) ≤ ((R+2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (R+2)
  have h3 : (2*M*t)^(R+2)/((R+2).factorial:ℝ) ≤ (2*M*t)^(R+2) :=
    div_le_self (by positivity) hf1
  have h4 : (2*M*t)^(R+2) ≤ (2*((R:ℝ)+2)*t)^(R+2) :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hM]) ht) _
  have h5 : (2*((R:ℝ)+2)*t)^(R+2)=E*t*x := by
    rw [mul_pow,←hE,hx]
    ring
  have h6 : E*t*x ≤ x/(2*A) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left htE hx0
    linarith only [h]
  have h7 : x/A=2*(x/(2*A)) := by
    field_simp
  linarith only [h1,h3,h4,h5,h6,h7]

/-- **Spread floor.** If the chain has enough good sites at pairwise distance
at least 4R+9, namely 140(R+1)! ≤ #sites · t^(R+1), and t ≤ t_R, then no
unitary of spread R is within 2/5 of exp(-itH) up to a phase. -/
theorem spread_floor (u : PathShell n) (R : ℕ) {t : ℝ} (ht : 0 < t) (ht₀ : t ≤ spreadTime R)
    (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' →
      s.val+(2*(2*R+3)+3) ≤ s'.val ∨ s'.val+(2*(2*R+3)+3) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+R+1 ≤ n+1)
    (hgood : ∀ s ∈ G, ‖coreHamiltonian (-u) s (2*R+3)-pathChain (shift s) R‖ ≤ spreadEps R)
    (hcard : 2*spreadCount R ≤ (G.card:ℝ)*t^(R+1))
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) : 2/5 < ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A,hA⟩ : ∃ A : ℝ, A=((R+1).factorial:ℝ) := ⟨_,rfl⟩
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E=(2*((R:ℝ)+2))^(R+2) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℝ, F=(2*((R:ℝ)+2))^(2*R+3) := ⟨_,rfl⟩
  obtain ⟨c₁,hc₁⟩ : ∃ c₁ : ℝ, c₁=spreadCount R := ⟨_,rfl⟩
  obtain ⟨ε,hε⟩ : ∃ ε : ℝ, ε=spreadEps R := ⟨_,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x=t^(R+1) := ⟨_,rfl⟩
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast Nat.factorial_pos (R+1)
  have hc₁A : c₁=70*A := by rw [hc₁,spreadCount,hA]
  have hc₁1 : 1 ≤ c₁ := by linarith only [hc₁A,hA1]
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hF0 : 0 ≤ F := by
    rw [hF]
    positivity
  -- the date is small
  have hD : t*(2*A*E+100*c₁^2*F+1) ≤ 1 := by
    have h := ht₀
    rw [spreadTime,←hA,←hE,←hF,←hc₁] at h
    rwa [le_div_iff₀ (by positivity)] at h
  have ht1 : t ≤ 1 := by
    have h : 0 ≤ t*(2*A*E+100*c₁^2*F) := by positivity
    linarith only [hD,h]
  have htE : t*(2*A*E) ≤ 1 := by
    have h : 0 ≤ t*(100*c₁^2*F+1) := by positivity
    linarith only [hD,h]
  have htF : t*(100*c₁^2*F) ≤ 1 := by
    have h : 0 ≤ t*(2*A*E+1) := by positivity
    linarith only [hD,h]
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact pow_le_one₀ ht.le ht1
  -- the tolerance and the size of the truncated chain
  have hεpos : 0 < ε := by
    rw [hε]
    exact spreadEps_pos R
  have hεeq : 2*((R:ℝ)+1)*(2*((R:ℝ)+2))^(R+1)*ε=1 := by
    rw [hε,spreadEps]
    field_simp
  have hε1 : ε ≤ 1 := by
    have h2 : (1:ℝ) ≤ (2*((R:ℝ)+2))^(R+1) := one_le_pow₀ (by linarith only [hR0])
    have h3 : (2*((R:ℝ)+2))^(R+1)*ε ≤ 2*((R:ℝ)+1)*((2*((R:ℝ)+2))^(R+1)*ε) := by
      have h4 : 0 ≤ (2*((R:ℝ)+2))^(R+1)*ε := by positivity
      nlinarith only [h4,hR0]
    have h5 := mul_le_mul_of_nonneg_right h2 hεpos.le
    linarith only [h3,h5,hεeq]
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M=(R:ℝ)+1+ε := ⟨_,rfl⟩
  have hM0 : 0 ≤ M := by linarith only [hM,hR0,hεpos]
  have hM2 : M ≤ (R:ℝ)+2 := by linarith only [hM,hε1]
  have hfac : 2*((R:ℝ)+1)*(2*M)^(R+1)*ε ≤ 1 := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*M)
      (by linarith only [hM2] : 2*M ≤ 2*((R:ℝ)+2)) (R+1)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*((R:ℝ)+1)*ε)
    linarith only [h',hεeq]
  have hτ := tau_ge ht.le hM0 hM2 hA hE hx hfac htE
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
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : ℝ, e₀=2*(2*M*t)^(2*R+3) := ⟨_,rfl⟩
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    positivity
  have he₀F : e₀ ≤ 2*F*(x^2*t) := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*M*t)
      (mul_le_mul_of_nonneg_right (by linarith only [hM2] : 2*M ≤ 2*((R:ℝ)+2)) ht.le) (2*R+3)
    rw [mul_pow (2*((R:ℝ)+2)) t,←hF] at h
    have ht3 : t^(2*R+3)=x^2*t := by
      rw [hx]
      ring
    rw [ht3] at h
    rw [he₀]
    linarith only [h]
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hFt : c₁^2*F*t ≤ 1/100 := by linarith only [htF]
  have h1 : (N:ℝ)*e₀ ≤ N*(2*F*(x^2*t)) := mul_le_mul_of_nonneg_left he₀F hN0
  have ha : (N:ℝ)*e₀ ≤ 4/100 := by
    have h2 : (2*F*t*x)*(N*x) ≤ (2*F*t*x)*(2*c₁) :=
      mul_le_mul_of_nonneg_left hNx2 (by positivity)
    have h3 : (2*F*t*(2*c₁))*x ≤ (2*F*t*(2*c₁))*1 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h4 : (c₁*F*t)*1 ≤ (c₁*F*t)*c₁ := mul_le_mul_of_nonneg_left hc₁1 (by positivity)
    linarith only [h1,h2,h3,h4,hFt]
  have hb : (N:ℝ)*(N*e₀) ≤ 8/100 := by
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
      mul_le_mul ha ha (by positivity) (by norm_num)
    linarith only [ha,hb,h8]
  have hmain := spread_fit_site_count u (R := R) (p := 2*R+3) (t := t) (ρ := 2/5) (ε := ε)
    (by omega) ht.le le_rfl G' (fun s hs s' hs' => hsep s (hG'G hs) s' (hG'G hs'))
    (fun s hs => hend s (hG'G hs))
    (fun s hs => by
      rw [hε]
      exact hgood s (hG'G hs))
    (by
      rw [←hM,←he₀]
      exact hsmall)
    (by
      rw [hG'card,←hM,←he₀]
      exact herr) hV hspread hz hcon
  rw [hG'card,←hM,←hx,←hA] at hmain
  have h14 : (1-(2/5:ℝ)^2/2)=23/25 := by norm_num
  rw [h14] at hmain
  have h11 := mul_le_mul_of_nonneg_left hτ hN0
  have h12 : c₁/(2*A) ≤ N*(x/(2*A)) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hNx1 (by positivity)
  have h13 : c₁/(2*A)=35 := by
    rw [hc₁A]
    field_simp
    norm_num
  have hpi : π^2 < 10 := by nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  linarith only [hmain,h11,h12,h13,hpi]

#print axioms spread_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
