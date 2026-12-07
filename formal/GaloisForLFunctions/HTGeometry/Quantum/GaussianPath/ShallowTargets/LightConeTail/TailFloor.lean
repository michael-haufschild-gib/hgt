import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.WindowTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ScaledWindows

/-!
# Windows known to relative accuracy 1/B forbid fits of spread R

Let B ≥ 4R+4 and T_B = 1/(64(B+2)²). Call a site good when the couplings of
the terms meeting the sites within 2B+3 steps of it are within
η_B = 1/(200(B+1)) of minus the path of B+1 bonds σ¹σ⁰ to its right. Then the
truncated chain at a good site has norm at most B+2, the bonds across the
first R+1 cuts are within 9η_B of the path, and the tail of the light cone
gives the signal (2t)^(R+1)/(R+1)! at distance R+1 for t ≤ T_B. The
truncation errors 2(2(B+2)t)^(2B+3) are so small against T_B^(2R+2) that

  if T_B/2 ≤ t ≤ T_B and the chain has 66(R+1)!/T_B^(R+1) good sites at
  pairwise distance at least 4B+9, no unitary V of spread R has
  ‖exp(-itH) - zV‖ ≤ 2/5 for a phase z.

Only the ratio of accuracy to range, 1/B, enters the windows: their number is
e^{O(R log R)}, not e^{O(R² log R)} as for windows controlled by the Taylor
series of the whole truncated chain.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- Half-width of the box of the window of B+1 bonds. -/
def tailRadius (B : ℕ) : ℝ := 1/(200*((B:ℝ)+1))

/-- The last rescaled date served by the window of B+1 bonds. -/
def tailDate (B : ℕ) : ℝ := 1/(64*((B:ℝ)+2)^2)

/-- Number of windows needed against spread R. -/
def tailCount (R B : ℕ) : ℝ := 66*((R+1).factorial:ℝ)/tailDate B^(R+1)

theorem tailRadius_pos (B : ℕ) : 0 < tailRadius B := by
  unfold tailRadius
  positivity

theorem tailDate_pos (B : ℕ) : 0 < tailDate B := by
  unfold tailDate
  positivity

/-- **Signal of a window known to relative accuracy 1/R.** If the couplings
meeting the sites within p steps of s are within η of the path of B+1 bonds,
R ≤ B, 144(R+1)η ≤ 1, and the truncated chain has norm at most M with
2(M+2)t ≤ 1/20, then the truncated probe at s fails to commute with σ¹ at
distance R+1 by at least (2t)^(R+1)/(R+1)!. -/
theorem tail_signal_ge (w : PathShell n) (s : Fin (n+2)) {R B p : ℕ} (hRB : R ≤ B)
    (hRp : R ≤ p) (hs : s.val+B+1 ≤ n+1) {M η t : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hM : ‖coreHamiltonian w s p‖ ≤ M)
    (h : ∀ l ∈ (probeCore s p).biUnion pathIncidentLabels, |w l-refShell s B l| ≤ η)
    (hη1 : 144*((R:ℝ)+1)*η ≤ 1) (hdate : 2*(M+2)*t ≤ 1/20) :
    (2*t)^(R+1)/((R+1).factorial:ℝ) ≤
      ‖localProbe w s 0 p t*probe (shift s (R+1)) 1-
        probe (shift s (R+1)) 1*localProbe w s 0 p t‖ := by
  have h0 := localProbe_tail_signal w s hRB hRp hs ht hη hM h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ=9*η := ⟨_,rfl⟩
  rw [←hδ] at h0
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have hRδ : ((R:ℝ)+1)*δ ≤ 1/16 := by
    have e : ((R:ℝ)+1)*δ=(144*((R:ℝ)+1)*η)/16 := by
      rw [hδ]
      ring
    rw [e]
    linarith only [hη1]
  have hδ1 : δ ≤ 1 := by
    have h1 : δ ≤ ((R:ℝ)+1)*δ := le_mul_of_one_le_left hδ0 (by linarith only [hR0])
    linarith only [h1,hRδ]
  -- (1+δ)^(R+1) ≤ 9/8
  have hE : (1+δ)^(R+1) ≤ 9/8 := by
    have h1 : (1+δ)^(R+1) ≤ Real.exp δ^(R+1) :=
      pow_le_pow_left₀ (by linarith only [hδ0]) (by linarith only [Real.add_one_le_exp δ]) _
    rw [←Real.exp_nat_mul] at h1
    have hy0 : (0:ℝ) ≤ ((R+1:ℕ):ℝ)*δ := by positivity
    have hy : |((R+1:ℕ):ℝ)*δ| ≤ 1 := by
      rw [abs_of_nonneg hy0]
      push_cast
      linarith only [hRδ]
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le hy)).2
    rw [abs_of_nonneg hy0] at h2
    push_cast at h1 h2
    linarith only [h1,h2,hRδ]
  -- e^{2(M+1+δ)t} - 1 ≤ 1/10
  have hy0 : 0 ≤ 2*(M+(1+δ))*t := by positivity
  have hy1 : 2*(M+(1+δ))*t ≤ 1/20 := by
    have e : 2*(M+2)*t-2*(M+(1+δ))*t=2*((1-δ)*t) := by ring
    have h1 := mul_nonneg (by linarith only [hδ1] : (0:ℝ) ≤ 1-δ) ht
    linarith only [e,h1,hdate]
  have hX0 : 0 ≤ Real.exp (2*(M+(1+δ))*t)-1 := by linarith only [Real.one_le_exp hy0]
  have hX1 : Real.exp (2*(M+(1+δ))*t)-1 ≤ 1/10 := by
    have hy : |2*(M+(1+δ))*t| ≤ 1 := by
      rw [abs_of_nonneg hy0]
      linarith only [hy1]
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le hy)).2
    rw [abs_of_nonneg hy0] at h2
    linarith only [h2,hy1]
  obtain ⟨A,hA⟩ : ∃ A : ℝ, A=t^(R+1)/((R+1).factorial:ℝ) := ⟨_,rfl⟩
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P=(2:ℝ)^(R+1) := ⟨_,rfl⟩
  obtain ⟨E,hEd⟩ : ∃ E : ℝ, E=(1+δ)^(R+1) := ⟨_,rfl⟩
  obtain ⟨X,hXd⟩ : ∃ X : ℝ, X=Real.exp (2*(M+(1+δ))*t)-1 := ⟨_,rfl⟩
  have e1 : t^(R+1)/((R+1).factorial:ℝ)*(2^(R+2)-4*((R:ℝ)+1)*(2*(1+δ))^(R+1)*δ)-
      2*((2*(1+δ)*t)^(R+1)/((R+1).factorial:ℝ)*(Real.exp (2*(M+(1+δ))*t)-1))=
        (P*A)*(2-4*(E*(((R:ℝ)+1)*δ))-2*(E*X)) := by
    rw [hA,hP,hEd,hXd,mul_pow (2*(1+δ)) t,mul_pow (2:ℝ) (1+δ)]
    ring
  have e2 : (2*t)^(R+1)/((R+1).factorial:ℝ)=P*A := by
    rw [hP,hA]
    ring
  rw [←hEd] at hE
  rw [←hXd] at hX0 hX1
  have hPA : 0 ≤ P*A := by
    rw [hP,hA]
    positivity
  have hE0 : 0 ≤ E := by
    rw [hEd]
    positivity
  have h3 := mul_le_mul hE hRδ (by positivity) (by norm_num : (0:ℝ) ≤ 9/8)
  have h4 := mul_le_mul hE hX1 hX0 (by norm_num : (0:ℝ) ≤ 9/8)
  have h5 : 1 ≤ 2-4*(E*(((R:ℝ)+1)*δ))-2*(E*X) := by linarith only [h3,h4]
  have h6 := mul_le_mul_of_nonneg_left h5 hPA
  rw [e1] at h0
  rw [e2]
  linarith only [h0,h6]

/-- **Spread floor from windows known to relative accuracy 1/B.** Let
B ≥ 4R+4 and T_B/2 ≤ t ≤ T_B. If the chain has at least 66(R+1)!/T_B^(R+1)
sites at pairwise distance at least 4B+9 whose couplings within 2B+3 steps
are within η_B of minus the path of B+1 bonds, then no unitary of spread R is
within 2/5 of exp(-itH) up to a phase. -/
theorem tail_floor (u : PathShell n) {R B : ℕ} (hRB : 4*R+4 ≤ B) {t : ℝ}
    (ht1 : tailDate B/2 ≤ t) (ht2 : t ≤ tailDate B) (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' →
      s.val+(2*(2*B+3)+3) ≤ s'.val ∨ s'.val+(2*(2*B+3)+3) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+B+1 ≤ n+1)
    (hbox : ∀ s ∈ G, ∀ l ∈ (probeCore s (2*B+3)).biUnion pathIncidentLabels,
      |u l+refShell s B l| ≤ tailRadius B)
    (hcard : tailCount R B ≤ G.card)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) : 2/5 < ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T,hT⟩ : ∃ T : ℝ, T=tailDate B := ⟨_,rfl⟩
  obtain ⟨η,hηd⟩ : ∃ η : ℝ, η=tailRadius B := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : ℝ, b=(B:ℝ)+2 := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℝ, F=((R+1).factorial:ℝ) := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X : ℝ, X=T^(R+1) := ⟨_,rfl⟩
  obtain ⟨c₁,hc₁⟩ : ∃ c₁ : ℝ, c₁=66*F := ⟨_,rfl⟩
  have hcount : tailCount R B=c₁/X := by rw [tailCount,hc₁,hF,hX,hT]
  rw [←hT] at ht1 ht2
  rw [←hηd] at hbox
  rw [hcount] at hcard
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hRB' : 4*(R:ℝ)+4 ≤ B := by exact_mod_cast hRB
  have hb2 : 2 ≤ b := by linarith only [hb,hB0]
  have hTb : T=1/(64*b^2) := by rw [hT,tailDate,hb]
  have hT0 : 0 < T := by
    rw [hTb]
    positivity
  have hT1 : T ≤ 1 := by
    rw [hTb,div_le_one (by positivity)]
    nlinarith only [hb2]
  have ht0 : 0 < t := by linarith only [ht1,hT0]
  have hη0 : 0 ≤ η := by
    rw [hηd]
    exact (tailRadius_pos B).le
  have hF1 : 1 ≤ F := by
    rw [hF]
    exact_mod_cast Nat.factorial_pos (R+1)
  have hX0 : 0 < X := by
    rw [hX]
    positivity
  have hX1 : X ≤ 1 := by
    rw [hX]
    exact pow_le_one₀ hT0.le hT1
  have hc₁1 : 1 ≤ c₁ := by linarith only [hc₁,hF1]
  -- the truncated chain at a good site
  have h21 : 21*(2*((2*B+3:ℕ):ℝ)+1)*η ≤ 1 := by
    rw [hηd,tailRadius,mul_one_div,div_le_one (by positivity)]
    push_cast
    linarith only [hB0]
  have hcore : ∀ s ∈ G, ‖coreHamiltonian (-u) s (2*B+3)‖ ≤ b := fun s hs => by
    have h1 := good_of_couplings u s (R := B) (p := 2*B+3) (by omega) (hend s hs) hη0 (hbox s hs)
    have h2 := norm_add_le (pathChain (shift s) B)
      (coreHamiltonian (-u) s (2*B+3)-pathChain (shift s) B)
    rw [add_sub_cancel] at h2
    linarith only [h1,h2,h21,norm_pathChain_le (x := shift s) (R := B),hb]
  -- the signal of a good site
  have h144 : 144*((R:ℝ)+1)*η ≤ 1 := by
    rw [hηd,tailRadius,mul_one_div,div_le_one (by positivity)]
    linarith only [hRB',hR0]
  have hdt : 2*(b+2)*t ≤ 1/20 := by
    have h1 : 2*(b+2)*t ≤ 2*(b+2)*T := mul_le_mul_of_nonneg_left ht2 (by positivity)
    have h2 : 2*(b+2)*T ≤ 1/20 := by
      rw [hTb,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hb2]
    linarith only [h1,h2]
  have hsig : ∀ s ∈ G, 2*((2*t)^(R+1)/(2*F)) ≤
      ‖localProbe (-u) s 0 (2*B+3) t*probe (shift s (R+1)) 1-
        probe (shift s (R+1)) 1*localProbe (-u) s 0 (2*B+3) t‖ := fun s hs => by
    have h1 := tail_signal_ge (-u) s (R := R) (B := B) (p := 2*B+3) (by omega) (by omega)
      (hend s hs) ht0.le hη0 (hcore s hs) (fun l hl => by
        have e : (-u) l-refShell s B l= -(u l+refShell s B l) := by
          rw [PiLp.neg_apply]
          ring
        rw [e,abs_neg]
        exact hbox s hs l hl) h144 hdt
    rw [←hF] at h1
    calc 2*((2*t)^(R+1)/(2*F))=(2*t)^(R+1)/F := by
          field_simp
      _ ≤ _ := h1
  -- the windows used
  obtain ⟨N,hN⟩ : ∃ N : ℕ, N=⌈c₁/X⌉₊ := ⟨_,rfl⟩
  have hN1 : c₁/X ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have hN2 : (N:ℝ) < c₁/X+1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one (by positivity)
  have hNx1 : c₁ ≤ N*X := by rwa [div_le_iff₀ hX0] at hN1
  have hNx2 : N*X ≤ 2*c₁ := by
    have h : (N:ℝ)*X < (c₁/X+1)*X := mul_lt_mul_of_pos_right hN2 hX0
    rw [add_mul,div_mul_cancel₀ _ hX0.ne',one_mul] at h
    linarith only [h,hX1,hc₁1]
  have hNG : N ≤ G.card := by
    rw [hN]
    exact Nat.ceil_le.mpr hcard
  obtain ⟨G',hG'G,hG'card⟩ := Finset.exists_subset_card_eq hNG
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hNone : (1:ℝ) ≤ N := by
    have h := mul_le_of_le_one_right hN0 hX1
    linarith only [h,hNx1,hc₁1]
  -- truncation errors against the signal
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : ℝ, e₀=2*(2*b*t)^(2*B+3) := ⟨_,rfl⟩
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    positivity
  have hpow1 : (1045440:ℝ)*64^(2*R+2) ≤ 32^(2*B+3) := by
    have h : (1045440:ℕ)*64^(2*R+2) ≤ 32^(2*B+3) := by
      have e1 : (64:ℕ)^(2*R+2)=2^(6*(2*R+2)) := by rw [pow_mul]; norm_num
      have e2 : (32:ℕ)^(2*B+3)=2^(5*(2*B+3)) := by rw [pow_mul]; norm_num
      rw [e1,e2]
      calc (1045440:ℕ)*2^(6*(2*R+2)) ≤ 2^21*2^(6*(2*R+2)) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = 2^(21+6*(2*R+2)) := by rw [pow_add]
        _ ≤ 2^(5*(2*B+3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h
  have hFb : F ≤ b^(R+1) := by
    have h : (R+1).factorial ≤ (B+2)^(R+1) :=
      (Nat.factorial_le_pow (R+1)).trans (Nat.pow_le_pow_left (by omega) (R+1))
    rw [hF,hb]
    exact_mod_cast h
  have hF2 : F^2 ≤ b^(2*R+2) := by
    have h := pow_le_pow_left₀ (by linarith only [hF1]) hFb 2
    rwa [←pow_mul,show (R+1)*2=2*R+2 by ring] at h
  have hbpow : b^(6*R+6) ≤ b^(2*B+3) := pow_le_pow_right₀ (by linarith only [hb2]) (by omega)
  have key : e₀*(120*c₁^2) ≤ X^2 := by
    have h2bt : 2*b*t ≤ 1/(32*b) := by
      have h1 : 2*b*t ≤ 2*b*T := mul_le_mul_of_nonneg_left ht2 (by positivity)
      have e : 2*b*T=1/(32*b) := by
        rw [hTb]
        field_simp
        ring
      linarith only [h1,e]
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*b*t) h2bt (2*B+3)
    rw [_root_.one_div_pow] at hp
    have hX2 : X^2=1/(64*b^2)^(2*R+2) := by
      rw [hX,hTb,←pow_mul,_root_.one_div_pow,show (R+1)*2=2*R+2 by ring]
    have hmain : 2*(120*c₁^2)*(64*b^2)^(2*R+2) ≤ (32*b)^(2*B+3) := by
      calc 2*(120*c₁^2)*(64*b^2)^(2*R+2)=1045440*64^(2*R+2)*(F^2*b^(4*R+4)) := by
            rw [hc₁]
            ring
        _ ≤ 1045440*64^(2*R+2)*(b^(2*R+2)*b^(4*R+4)) := by gcongr
        _ = (1045440*64^(2*R+2))*b^(6*R+6) := by ring
        _ ≤ 32^(2*B+3)*b^(2*B+3) := mul_le_mul hpow1 hbpow (by positivity) (by positivity)
        _ = (32*b)^(2*B+3) := by rw [mul_pow]
    have h1 : e₀*(120*c₁^2) ≤ (2*(120*c₁^2))/(32*b)^(2*B+3) := by
      rw [he₀]
      have h3 := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 2*(120*c₁^2))
      calc 2*(2*b*t)^(2*B+3)*(120*c₁^2)=(2*b*t)^(2*B+3)*(2*(120*c₁^2)) := by ring
        _ ≤ 1/(32*b)^(2*B+3)*(2*(120*c₁^2)) := h3
        _ = (2*(120*c₁^2))/(32*b)^(2*B+3) := by ring
    have h2 : (2*(120*c₁^2))/(32*b)^(2*B+3) ≤ 1/(64*b^2)^(2*R+2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hmain
    rw [hX2]
    exact h1.trans h2
  have hNN : (N:ℝ)*N*e₀ ≤ 1/30 := by
    have h1 : (N*X)*(N*X)*e₀ ≤ (2*c₁)*(2*c₁)*e₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hNx2 hNx2 (by positivity) (by positivity)) he₀0
    have h2 : (2*c₁)*(2*c₁)*e₀ ≤ X^2/30 := by linarith only [key]
    have e : (N*X)*(N*X)*e₀=((N:ℝ)*N*e₀)*X^2 := by ring
    have h3 : ((N:ℝ)*N*e₀)*X^2 ≤ (1/30)*X^2 := by
      rw [←e]
      linarith only [h1,h2]
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hNe : (N:ℝ)*e₀ ≤ 1/30 := by
    have h := mul_le_mul_of_nonneg_right hNone (mul_nonneg hN0 he₀0)
    linarith only [h,hNN]
  have hsmall : e₀ ≤ 1/5 := by
    have h := mul_le_mul_of_nonneg_right hNone he₀0
    linarith only [h,hNe]
  have herr : 8*((N:ℝ)*e₀)+2*((N:ℝ)*e₀)*(2*(N:ℝ)+(N:ℝ)*e₀) ≤ 1 := by
    have h8 := mul_le_mul hNe hNe (by positivity) (by norm_num : (0:ℝ) ≤ 1/30)
    have e : 2*((N:ℝ)*e₀)*(2*(N:ℝ)+(N:ℝ)*e₀)=4*((N:ℝ)*N*e₀)+2*(((N:ℝ)*e₀)*((N:ℝ)*e₀)) := by
      ring
    rw [e]
    linarith only [hNe,hNN,h8]
  have hmain := spread_fit_site_count_of_signal u (R := R) (p := 2*B+3) (t := t) (ρ := 2/5)
    (M := b) (τ := (2*t)^(R+1)/(2*F)) (by omega) ht0.le le_rfl G'
    (fun s hs s' hs' => hsep s (hG'G hs) s' (hG'G hs'))
    (fun s hs => by
      have h := hend s (hG'G hs)
      omega)
    (fun s hs => hcore s (hG'G hs)) (fun s hs => hsig s (hG'G hs))
    (by
      rw [←he₀]
      exact hsmall)
    (by
      rw [hG'card,←he₀]
      exact herr) hV hspread hz hcon
  rw [hG'card] at hmain
  have h14 : (1-(2/5:ℝ)^2/2)=23/25 := by norm_num
  rw [h14] at hmain
  have hτ : X/(2*F) ≤ (2*t)^(R+1)/(2*F) :=
    div_le_div_of_nonneg_right (by
      rw [hX]
      exact pow_le_pow_left₀ hT0.le (by linarith only [ht1]) _) (by positivity)
  have h11 := mul_le_mul_of_nonneg_left hτ hN0
  have h12 : c₁/(2*F) ≤ N*(X/(2*F)) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hNx1 (by positivity)
  have h13 : c₁/(2*F)=33 := by
    rw [hc₁,div_eq_iff (by positivity)]
    ring
  have hpi : π^2 < 10 := by nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  linarith only [hmain,h11,h12,h13,hpi]

/-- **Floor from blocks in a scaled box.** If the blocks k ∈ S of 4B+9 rows
have all couplings within lam η_B of lam times the centre of the box, and
T_B/2 ≤ lam t ≤ T_B, then with 66(R+1)!/T_B^(R+1) ≤ #S no unitary of spread R
is within 2/5 of exp(-itH) up to a phase. -/
theorem tail_floor_of_scaled_boxes (ω : PathPauliDisorder) {R B : ℕ} (hRB : 4*R+4 ≤ B)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (4*B+9)*(k+1) ≤ n+2 ∧ ∀ j, ω (blockCoord B (k,j)) ∈
      Set.Icc (lam*(boxCentre B j-tailRadius B)) (lam*(boxCentre B j+tailRadius B)))
    {t : ℝ} (ht1 : tailDate B/2 ≤ lam*t) (ht2 : lam*t ≤ tailDate B)
    (hcard : tailCount R B ≤ S.card)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) :
    2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  classical
  have hS' : ∀ k ∈ S, ∀ j, lam⁻¹*ω (blockCoord B (k,j)) ∈
      Set.Icc (boxCentre B j-tailRadius B) (boxCentre B j+tailRadius B) := fun k hk j =>
    ⟨(le_inv_mul_iff₀ hlam).mpr ((hS k hk).2 j).1,(inv_mul_le_iff₀ hlam).mpr ((hS k hk).2 j).2⟩
  have hval (k : ℕ) (hk : k ∈ S) := blockSite_val (n := n) (hS k hk).1
  have hstep (k : ℕ) : (4*B+9)*(k+1)=(4*B+9)*k+(4*B+9) := by ring
  have hinj : Set.InjOn (blockSite (n := n) B) (S : Set ℕ) := by
    intro k hk k' hk' h
    have h' := congrArg Fin.val h
    rw [hval k hk,hval k' hk'] at h'
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*B+9) (by omega)
  have hGcard : (S.image (blockSite (n := n) B)).card=S.card := Finset.card_image_of_injOn hinj
  have hsep : ∀ s ∈ S.image (blockSite (n := n) B), ∀ s' ∈ S.image (blockSite (n := n) B),
      s ≠ s' → s.val+(2*(2*B+3)+3) ≤ s'.val ∨ s'.val+(2*(2*B+3)+3) ≤ s.val := by
    intro s hs s' hs' hne
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hs'
    rw [hval k hk,hval k' hk']
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hkk with h | h
    · left
      have h1 : (4*B+9)*k+(4*B+9) ≤ (4*B+9)*k' := by
        rw [←hstep k]
        exact Nat.mul_le_mul_left (4*B+9) h
      omega
    · right
      have h1 : (4*B+9)*k'+(4*B+9) ≤ (4*B+9)*k := by
        rw [←hstep k']
        exact Nat.mul_le_mul_left (4*B+9) h
      omega
  have hend : ∀ s ∈ S.image (blockSite (n := n) B), s.val+B+1 ≤ n+1 := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have h1 := (hS k hk).1
    have h2 := hstep k
    rw [hval k hk]
    omega
  have hbox : ∀ s ∈ S.image (blockSite (n := n) B),
      ∀ l ∈ (probeCore s (2*B+3)).biUnion pathIncidentLabels,
        |pathPauliDisorderShell (fun x => lam⁻¹*ω x) n l+refShell s B l| ≤ tailRadius B := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    exact couplings_of_box (fun x => lam⁻¹*ω x) (hS k hk).1 (hS' k hk)
  have h := tail_floor (pathPauliDisorderShell (fun x => lam⁻¹*ω x) n) hRB ht1 ht2
    (S.image (blockSite (n := n) B)) hsep hend hbox (by rw [hGcard]; exact hcard) hV hspread hz
  rwa [disorderShell_scale,unitaryEvolution_smul_shell,←mul_assoc,inv_mul_cancel₀ hlam.ne',
    one_mul] at h

#print axioms tail_signal_ge
#print axioms tail_floor
#print axioms tail_floor_of_scaled_boxes
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
