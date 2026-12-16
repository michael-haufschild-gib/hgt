import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.TwoSidedSignal

/-!
# A unitary of spread r+1 near the evolution: few windows where two signals meet

Let U = exp(-itH) and let V be a unitary of spread R = r+1 with
‖U - zV‖ ≤ ρ ≤ 2/5 for a phase z. For a site s put z_s = s+R and y = s+2R.
The reflections V σ⁰_s V* and V σ¹_y V* act on [s-R, s+R] and [y-R, y+R],
which meet only at z_s, and they commute; so their parts acting at z_s commute
(the site average removes z_s from both supports).

For the truncated probes A = c_s and B = c_y of the chain the active parts at
z_s are at most a = 2(2Mt)^R/R!, and if ‖[Δ A, Δ B]‖ ≥ 8τ(a+τ) then one of the
two reflections moves by at least τ: perturbing A' to A and B' to B by at most
m changes the commutator of the active parts by at most 8m(a+m).

Choosing in each window the probe that moves more, the moves of reflections on
disjoint windows add up: for windows [s-p-1, s+2R+p+1] pairwise disjoint,

  (1 - ρ²/2) · #windows · τ ≤ 3π².

Against the one-sided count, a window now costs τ ≍ t^R instead of t^(R+1).
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

private theorem norm_comm_le' (X Y : Reg (n+2)) : ‖X*Y-Y*X‖ ≤ 2*‖X‖*‖Y‖ := by
  have h := (norm_sub_le (X*Y) (Y*X)).trans (add_le_add (norm_mul_le X Y) (norm_mul_le Y X))
  linarith only [h, mul_comm ‖X‖ ‖Y‖]

/-- **The circuit side.** For V of spread R ≥ 1 the images of σ⁰_s and σ¹_y,
y = s+2R, have commuting parts acting at z = s+R. -/
theorem siteActive_conj_commute {R : ℕ} (hR : 0 < R) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {s y z : Fin (n+2)}
    (hy : y.val = s.val+2*R) (hzv : z.val = s.val+R) :
    Commute (siteActive z (V*probe s 0*star V)) (siteActive z (V*probe y 1*star V)) := by
  have hVV : star V*V=1 := Unitary.star_mul_self_of_mem hV
  have hsy : Disjoint ({s} : Finset (Fin (n+2))) {y} := Finset.disjoint_singleton.mpr fun h => by
    have := congrArg Fin.val h
    omega
  have hab : Commute (probe s 0) (probe y 1) :=
    commute_of_isSiteSupported_disjoint hsy (probe_supported s 0) (probe_supported y 1)
  have key (X Y : Reg (n+2)) : V*X*star V*(V*Y*star V)=V*(X*Y)*star V := by
    calc V*X*star V*(V*Y*star V)=V*X*(star V*V)*Y*star V := by simp only [mul_assoc]
      _ = V*(X*Y)*star V := by
        rw [hVV, mul_one]
        simp only [mul_assoc]
  have hc : Commute (V*probe s 0*star V) (V*probe y 1*star V) := by
    show V*probe s 0*star V*(V*probe y 1*star V)=V*probe y 1*star V*(V*probe s 0*star V)
    rw [key, key, hab.eq]
  refine commute_siteActive (hspread {s} _ (probe_supported s 0))
    (hspread {y} _ (probe_supported y 1)) (fun w hw hw' => ?_) hc
  obtain ⟨s', hs', h1, h2⟩ := mem_thicken.mp hw
  obtain ⟨y', hy', h3, h4⟩ := mem_thicken.mp hw'
  rw [mem_singleton] at hs' hy'
  subst hs' hy'
  exact Fin.ext (by omega)

/-- **One window.** If the active parts at v of A', B' commute, those of A, B
are at most a, and their commutator is at least 8τ(a+τ), then A or B is at
distance at least τ from its primed partner. -/
theorem window_move {A B A' B' : Reg (n+2)} (v : Fin (n+2)) {a τ : ℝ}
    (hA'B' : Commute (siteActive v A') (siteActive v B'))
    (hA : ‖siteActive v A‖ ≤ a) (hB : ‖siteActive v B‖ ≤ a)
    (hsig : 8*τ*(a+τ) ≤ ‖siteActive v A*siteActive v B-siteActive v B*siteActive v A‖) :
    τ ≤ max ‖A-A'‖ ‖B-B'‖ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max ‖A-A'‖ ‖B-B'‖ := ⟨_, rfl⟩
  rw [← hm]
  have hmA : ‖A-A'‖ ≤ m := hm ▸ le_max_left _ _
  have hmB : ‖B-B'‖ ≤ m := hm ▸ le_max_right _ _
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hmA
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hA
  have hdA : ‖siteActive v A-siteActive v A'‖ ≤ 2*m := by
    rw [← map_sub]
    exact (norm_siteActive_le v _).trans (by linarith only [hmA])
  have hdB : ‖siteActive v B-siteActive v B'‖ ≤ 2*m := by
    rw [← map_sub]
    exact (norm_siteActive_le v _).trans (by linarith only [hmB])
  have hA'n : ‖siteActive v A'‖ ≤ a+2*m := by
    have h := norm_sub_le (siteActive v A) (siteActive v A-siteActive v A')
    rw [sub_sub_cancel] at h
    linarith only [h, hA, hdA]
  obtain ⟨X, hX⟩ : ∃ X : Reg (n+2), X = siteActive v A := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Reg (n+2), Y = siteActive v B := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Reg (n+2), X' = siteActive v A' := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : Reg (n+2), Y' = siteActive v B' := ⟨_, rfl⟩
  rw [← hX] at hsig hA hdA
  rw [← hY] at hsig hB hdB
  rw [← hX'] at hdA hA'n
  rw [← hY'] at hdB
  rw [← hX', ← hY'] at hA'B'
  have h0 : X'*Y'-Y'*X' = 0 := sub_eq_zero.mpr hA'B'.eq
  have e : X*Y-Y*X = ((X-X')*Y-Y*(X-X'))+(X'*(Y-Y')-(Y-Y')*X') := by
    calc X*Y-Y*X = ((X-X')*Y-Y*(X-X'))+(X'*(Y-Y')-(Y-Y')*X')+(X'*Y'-Y'*X') := by noncomm_ring
      _ = _ := by rw [h0, add_zero]
  have h1 := norm_comm_le' (X-X') Y
  have h2 := norm_comm_le' X' (Y-Y')
  have h3 := norm_add_le ((X-X')*Y-Y*(X-X')) (X'*(Y-Y')-(Y-Y')*X')
  rw [← e] at h3
  have k1 : ‖X-X'‖*‖Y‖ ≤ (2*m)*a := mul_le_mul hdA hB (norm_nonneg _) (by linarith only [hm0])
  have k2 : ‖X'‖*‖Y-Y'‖ ≤ (a+2*m)*(2*m) := mul_le_mul hA'n hdB (norm_nonneg _) (by linarith only [ha0, hm0])
  have hS : 8*τ*(a+τ) ≤ 8*m*(a+m) := by linarith only [hsig, h1, h2, h3, k1, k2]
  by_contra hlt
  push Not at hlt
  have hτ : 0 < τ := lt_of_le_of_lt hm0 hlt
  nlinarith only [hS, hlt, hm0, ha0, hτ]

/-- **Moves of truncated probes add up.** For truncated probes at sites q j with
letters α j, on pairwise disjoint windows containing their (p+1)-balls, the
total distance to the reflections V σ V* of a unitary V of spread R ≤ p+1 near
the evolution is at most 3π²/(1-ρ²/2), as long as the truncation errors stay
small. -/
theorem probe_fold_bound (u : PathShell n) {R p : ℕ} (hRp : R ≤ p+1) {t ρ M : ℝ} (ht : 0 ≤ t)
    (hρ : ρ ≤ 2/5) {C : Type*} [Fintype C] [DecidableEq C] (q : C → Fin (n+2)) (α : C → Fin 3)
    (S : C → Finset (Fin (n+2))) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hS : ∀ j, ball (p+1) (q j) ⊆ S j) (hcore : ∀ j, ‖coreHamiltonian (-u) (q j) p‖ ≤ M)
    (hsmall : 2*(2*M*t)^p ≤ 1/5)
    (herr : 8*((Fintype.card C:ℝ)*(2*(2*M*t)^p))+2*((Fintype.card C:ℝ)*(2*(2*M*t)^p))*
      (2*(Fintype.card C:ℝ)+(Fintype.card C:ℝ)*(2*(2*M*t)^p)) ≤ 1)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ ≤ ρ) :
    (1-ρ^2/2)*∑ j, ‖localProbe (-u) (q j) (α j) p t-V*probe (q j) (α j)*star V‖ ≤ 3*π^2 := by
  rcases isEmpty_or_nonempty C with hC | ⟨⟨j₀⟩⟩
  · rw [Finset.univ_eq_empty, sum_empty, mul_zero]
    positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hcore j₀)
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : ℝ, e₀=2*(2*M*t)^p := ⟨_,rfl⟩
  rw [←he₀] at hsmall herr
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    positivity
  obtain ⟨U,hU⟩ : ∃ U : Reg (n+2), U=unitaryEvolution (pathHamiltonian u) t := ⟨_,rfl⟩
  rw [←hU] at hfit
  have hUu : U ∈ unitary (Reg (n+2)) := by
    rw [hU]
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hfit
  have hδ : 0 ≤ 1-ρ^2/2 := by nlinarith only [hρ,hρ0]
  -- the chain reversed in sign evolves by the adjoint
  have hneg : unitaryEvolution (pathHamiltonian (-u)) t=star U := by
    rw [hU,show pathHamiltonian (-u)= -pathHamiltonian u from (pathHamiltonianLM n).map_neg u,
      ←EigenlineSignals.adjoint_evolution ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ t]
    simp only [unitaryEvolution,smul_neg,neg_smul,neg_neg]
  have hVV : star V*V=1 := Unitary.star_mul_self_of_mem hV
  have hVV' : V*star V=1 := Unitary.mul_star_self_of_mem hV
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hzz' : star z*z=1 := (mul_comm _ _).trans hzz
  have hzs : ‖star z‖=1 := by rw [norm_star,hz]
  have hUn : ‖star U‖=1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary hUu
  have hVn : ‖star V‖=1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary hV
  have hWn : ‖z • V‖=1 := CStarRing.norm_of_mem_unitary (phase_smul_unitary hV hz)
  -- the reflections V σ V* and the truncated probes
  have hc : ∀ j, (V*probe (q j) (α j)*star V).IsHermitian := fun j =>
    Matrix.isHermitian_mul_mul_conjTranspose V (probe_isHermitian _ _)
  have hc2 : ∀ j, V*probe (q j) (α j)*star V*(V*probe (q j) (α j)*star V)=1 := fun j => by
    calc V*probe (q j) (α j)*star V*(V*probe (q j) (α j)*star V)
        =V*probe (q j) (α j)*(star V*V)*probe (q j) (α j)*star V := by simp only [mul_assoc]
      _ = V*(probe (q j) (α j)*probe (q j) (α j))*star V := by
        rw [hVV,mul_one]
        simp only [mul_assoc]
      _ = 1 := by rw [probe_mul_self,mul_one,hVV']
  have hcS : ∀ j, IsSiteSupported (S j) (V*probe (q j) (α j)*star V) :=
    fun j => IsSiteSupported.mono (fun v hv => hS j (by
      obtain ⟨s',hs',h1,h2⟩ := mem_thicken.mp hv
      rw [mem_singleton] at hs'
      subst hs'
      simp only [ball,mem_filter,mem_univ,true_and]
      omega)) (hspread {q j} (probe (q j) (α j)) (probe_supported _ _))
  have hcS' : ∀ j, IsSiteSupported (S j) (localProbe (-u) (q j) (α j) p t) :=
    fun j => IsSiteSupported.mono (fun v hv => hS j (by
      have := probeWindow_range (q j) p hv
      simp only [ball,mem_filter,mem_univ,true_and]
      omega)) (localProbe_supported (-u) (q j) (α j) p t)
  -- truncation of the evolved probes
  have htr : ∀ j, ‖U*probe (q j) (α j)*star U-localProbe (-u) (q j) (α j) p t‖ ≤ e₀ := fun j => by
    have h := localProbe_error_of_norm (-u) (q j) (α j) p (hcore j) ht
    rw [hneg,star_star] at h
    rw [he₀]
    exact h
  -- the two conjugations of one probe are 2ρ apart
  have hmoveU : ∀ j, ‖U*probe (q j) (α j)*star U-V*probe (q j) (α j)*star V‖ ≤ 2*ρ := fun j => by
    have hσn : ‖probe (q j) (α j)‖=1 := norm_probe _ _
    have e2 : (z • V)*probe (q j) (α j)*star (z • V)=V*probe (q j) (α j)*star V := by
      rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
    have e : U*probe (q j) (α j)*star U-V*probe (q j) (α j)*star V=
        (U-z • V)*probe (q j) (α j)*star U+(z • V)*probe (q j) (α j)*star (U-z • V) := by
      rw [←e2,star_sub]
      noncomm_ring
    have h1 : ‖(U-z • V)*probe (q j) (α j)*star U‖ ≤ ρ := by
      have h := (norm_mul_le ((U-z • V)*probe (q j) (α j)) (star U)).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hUn,hσn,mul_one,mul_one] at h
      exact h.trans hfit
    have h2 : ‖(z • V)*probe (q j) (α j)*star (U-z • V)‖ ≤ ρ := by
      have h := (norm_mul_le ((z • V)*probe (q j) (α j)) (star (U-z • V))).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hWn,hσn,mul_one,one_mul,norm_star] at h
      exact h.trans hfit
    rw [e]
    exact (norm_add_le _ _).trans (by linarith only [h1,h2])
  have hd : ∀ j, ‖localProbe (-u) (q j) (α j) p t-V*probe (q j) (α j)*star V‖ ≤ 1 := fun j => by
    have h := norm_sub_le_norm_sub_add_norm_sub (localProbe (-u) (q j) (α j) p t)
      (U*probe (q j) (α j)*star U) (V*probe (q j) (α j)*star V)
    rw [norm_sub_rev (localProbe (-u) (q j) (α j) p t) (U*probe (q j) (α j)*star U)] at h
    linarith only [h,htr j,hmoveU j,hρ,hsmall]
  -- the sum of the probes and the unitary carrying V σ V* to U σ U*
  obtain ⟨B,hB⟩ : ∃ B : Reg (n+2), B=∑ j, probe (q j) (α j) := ⟨_,rfl⟩
  have hBh : B.IsHermitian := by
    rw [hB]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun j _ => probe_isHermitian _ _
  have hXsa : IsSelfAdjoint (V*B*star V) :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hBh).conjugate V
  have hP : star z • (U*star V) ∈ unitary (Reg (n+2)) :=
    phase_smul_unitary (mul_mem hUu (Unitary.star_mem hV)) hzs
  have hconj : star z • (U*star V)*(V*B*star V)*star (star z • (U*star V))=U*B*star U := by
    rw [star_smul,star_star,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz',
      one_smul,star_mul,star_star]
    calc U*star V*(V*B*star V)*(V*star U)=U*(star V*V)*B*(star V*V)*star U := by
          simp only [mul_assoc]
      _ = U*B*star U := by rw [hVV,mul_one,mul_one]
  have hdist : ‖1-star z • (U*star V)‖^2 ≤ 2*(1-(1-ρ^2/2)) := by
    have e : 1-star z • (U*star V)= -((star z • (U-z • V))*star V) := by
      rw [smul_sub,smul_smul,hzz',one_smul,sub_mul,Matrix.smul_mul,hVV']
      abel
    have hn : ‖(star z • (U-z • V))*star V‖ ≤ ρ := by
      have h := norm_mul_le (star z • (U-z • V)) (star V)
      rw [norm_smul,hzs,one_mul,hVn,mul_one] at h
      exact h.trans hfit
    rw [e,norm_neg]
    have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith only [h]
  have hcard : (univ : Finset C).card=Fintype.card C := card_univ
  have hX : ‖V*B*star V-∑ j, V*probe (q j) (α j)*star V‖ ≤ (Fintype.card C:ℝ)*e₀ := by
    have e1 : V*B*star V-∑ j, V*probe (q j) (α j)*star V=0 := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,sub_self]
    rw [e1,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) he₀0
  have hX' : ‖star z • (U*star V)*(V*B*star V)*star (star z • (U*star V))-
      ∑ j, localProbe (-u) (q j) (α j) p t‖ ≤ (Fintype.card C:ℝ)*e₀ := by
    have e1 : U*B*star U-∑ j, localProbe (-u) (q j) (α j) p t=
        ∑ j, (U*probe (q j) (α j)*star U-localProbe (-u) (q j) (α j) p t) := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    rw [hconj,e1]
    calc ‖∑ j, (U*probe (q j) (α j)*star U-localProbe (-u) (q j) (α j) p t)‖
        ≤ ∑ j, ‖U*probe (q j) (α j)*star U-localProbe (-u) (q j) (α j) p t‖ := norm_sum_le _ _
      _ ≤ ∑ _j : C, e₀ := sum_le_sum fun j _ => htr j
      _ = (Fintype.card C:ℝ)*e₀ := by rw [sum_const,nsmul_eq_mul,hcard]
  have hcond : 8*((Fintype.card C:ℝ)*e₀)+2*((Fintype.card C:ℝ)*e₀)*
      (2*((univ : Finset C).card:ℝ)+(Fintype.card C:ℝ)*e₀) ≤ 1 := by
    rw [hcard]
    exact herr
  exact reflection_fold_bound S hdisj (fun j => V*probe (q j) (α j)*star V)
    (fun j => localProbe (-u) (q j) (α j) p t) hc hc2
    (fun j => localProbe_isHermitian (-u) (q j) (α j) p t)
    (fun j => localProbe_mul_self (-u) (q j) (α j) p t) hcS hcS' hd univ ⟨V*B*star V,hXsa⟩ hP hX hX'
    hδ hdist hcond

/-- **Few windows with two meeting signals.** Let V be a unitary of spread r+1
with ‖exp(-itH) - zV‖ ≤ ρ ≤ 2/5 for a phase z, and let G be sites whose windows
[s-p-1, s+2r+2+p+1] are pairwise disjoint, where the terms of -H meeting the
sites within p ≥ r steps of s and of s+2r+2 have norm at most M and the active
parts at s+r+1 of the two truncated probes have commutator at least 8τ(a+τ),
a = 2(2Mt)^(r+1)/(r+1)!. If the truncation errors stay small, then
(1-ρ²/2) · #G · τ ≤ 3π². -/
theorem two_sided_fit_count (u : PathShell n) {r p : ℕ} (hrp : r ≤ p) {t ρ M τ : ℝ}
    (ht : 0 ≤ t) (hρ : ρ ≤ 2/5) (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' →
      s.val+(2*r+2*p+5) ≤ s'.val ∨ s'.val+(2*r+2*p+5) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+2*r+2 ≤ n+1)
    (hcx : ∀ s ∈ G, ‖coreHamiltonian (-u) s p‖ ≤ M)
    (hcy : ∀ s ∈ G, ‖coreHamiltonian (-u) (shift s (2*r+2)) p‖ ≤ M)
    (hsig : ∀ s ∈ G, 8*τ*(2*((2*M*t)^(r+1)/((r+1).factorial:ℝ))+τ) ≤
      ‖siteActive (shift s (r+1)) (localProbe (-u) s 0 p t)*
          siteActive (shift s (r+1)) (localProbe (-u) (shift s (2*r+2)) 1 p t)-
        siteActive (shift s (r+1)) (localProbe (-u) (shift s (2*r+2)) 1 p t)*
          siteActive (shift s (r+1)) (localProbe (-u) s 0 p t)‖)
    (hsmall : 2*(2*M*t)^p ≤ 1/5)
    (herr : 8*((G.card:ℝ)*(2*(2*M*t)^p))+
      2*((G.card:ℝ)*(2*(2*M*t)^p))*(2*(G.card:ℝ)+(G.card:ℝ)*(2*(2*M*t)^p)) ≤ 1)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread (r+1) V) {z : ℂ}
    (hz : ‖z‖=1) (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ ≤ ρ) :
    (1-ρ^2/2)*((G.card:ℝ)*τ) ≤ 3*π^2 := by
  classical
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hfit
  have hδ : 0 ≤ 1-ρ^2/2 := by nlinarith only [hρ,hρ0]
  -- in each window one of the two reflections moves by τ
  have hpick : ∀ j : {s : Fin (n+2) // s ∈ G}, ∃ qa : Fin (n+2) × Fin 3,
      (qa = (j.val, 0) ∨ qa = (shift j.val (2*r+2), 1)) ∧
        τ ≤ ‖localProbe (-u) qa.1 qa.2 p t-V*probe qa.1 qa.2*star V‖ := fun j => by
    have hs := hend j.val j.2
    have hm := window_move (shift j.val (r+1))
      (siteActive_conj_commute (Nat.succ_pos r) hV hspread
        (show (shift j.val (2*r+2)).val = j.val.val+2*(r+1) by rw [shift_val (by omega)]; ring)
        (shift_val (by omega)))
      (norm_siteActive_localProbe_le (-u) hrp (mid_not_mem_left j.val r hs) (hcx j.val j.2) ht)
      (norm_siteActive_localProbe_le (-u) hrp (mid_not_mem_right j.val r hs) (hcy j.val j.2) ht)
      (hsig j.val j.2)
    rcases le_total ‖localProbe (-u) (shift j.val (2*r+2)) 1 p t-
        V*probe (shift j.val (2*r+2)) 1*star V‖
      ‖localProbe (-u) j.val 0 p t-V*probe j.val 0*star V‖ with h | h
    · exact ⟨(j.val, 0), Or.inl rfl, by rwa [max_eq_left h] at hm⟩
    · exact ⟨(shift j.val (2*r+2), 1), Or.inr rfl, by rwa [max_eq_right h] at hm⟩
  choose qa hqa using hpick
  have hcard : Fintype.card {s : Fin (n+2) // s ∈ G} = G.card := Fintype.card_coe G
  have hfold := probe_fold_bound u (R := r+1) (p := p) (by omega) ht hρ (fun j => (qa j).1)
    (fun j => (qa j).2)
    (fun j => univ.filter fun v : Fin (n+2) => v.val ≤ j.val.val+(2*r+2)+(p+1) ∧ j.val.val ≤ v.val+(p+1))
    (fun i j hij => by
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have h := hsep i.val i.2 j.val j.2 hne
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      simp only [mem_filter,mem_univ,true_and] at hv hv'
      omega)
    (fun j v hv => by
      have hs := hend j.val j.2
      simp only [ball,mem_filter,mem_univ,true_and] at hv ⊢
      rcases (hqa j).1 with h | h
      · rw [h] at hv
        dsimp only at hv
        omega
      · rw [h] at hv
        dsimp only at hv
        rw [shift_val (by omega)] at hv
        omega)
    (fun j => by
      rcases (hqa j).1 with h | h
      · rw [h]
        exact hcx j.val j.2
      · rw [h]
        exact hcy j.val j.2)
    hsmall (by rw [hcard]; exact herr) hV hspread hz hfit
  have hsum : (G.card:ℝ)*τ ≤ ∑ j, ‖localProbe (-u) (qa j).1 (qa j).2 p t-
      V*probe (qa j).1 (qa j).2*star V‖ := by
    calc (G.card:ℝ)*τ=∑ _j : {s : Fin (n+2) // s ∈ G}, τ := by
          rw [sum_const,nsmul_eq_mul,card_univ,hcard]
      _ ≤ _ := sum_le_sum fun j _ => (hqa j).2
  exact (mul_le_mul_of_nonneg_left hsum hδ).trans hfold

#print axioms siteActive_conj_commute
#print axioms window_move
#print axioms probe_fold_bound
#print axioms two_sided_fit_count
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
