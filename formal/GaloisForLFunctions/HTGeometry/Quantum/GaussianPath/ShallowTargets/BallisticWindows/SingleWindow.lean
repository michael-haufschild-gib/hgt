import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.MajoranaChain

/-!
# One clean window: no fit of spread below a fixed fraction of the date

Let H be a nearest-neighbour chain and s a site such that the terms of -H
meeting the sites within p ≥ 4m+2 steps of s are within ε of the path of
bonds P = ∑_{j ≤ 4m+1} σ¹_{s+j} σ⁰_{s+j+1}. The other terms of -H act outside
these sites and commute with P, so exp(itH) is within tε of a product in
which σ⁰_s is moved by P alone: it becomes ∑_k c_k(2t) f_k, c the wave on the
path of 4m+3 sites and f_k the frontier words of the window. For
m - 1 ≤ 2t ≤ m the wave has mass at least 1/64 beyond distance r+1 whenever
16(r+2) ≤ m, so the evolved σ⁰_s fails to commute with σ⁰_{s+r+1} by at least
1/4. A unitary V of spread r keeps V σ⁰_s V* within distance r of s. Hence

  if tε ≤ 1/100, m - 1 ≤ 2t ≤ m and 16(r+2) ≤ m, then every unitary V of
  spread r has ‖exp(-itH) - zV‖ > 1/20 for all phases z.

A single window forces the spread of a fit to grow linearly with the date.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegSingleWindow (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

/-- Conjugating a contraction by two nearby contractions. -/
private theorem conj_sub_le {A B σ : Reg (n+2)} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hσ : ‖σ‖ ≤ 1) :
    ‖star A*σ*A-star B*σ*B‖ ≤ 2*‖A-B‖ := by
  have e : star A*σ*A-star B*σ*B=star (A-B)*σ*A+star B*σ*(A-B) := by
    rw [star_sub]
    noncomm_ring
  have h1 : ‖star (A-B)*σ*A‖ ≤ ‖A-B‖*‖σ‖*‖A‖ := by
    have h := (norm_mul_le (star (A-B)*σ) A).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    rwa [norm_star] at h
  have h2 : ‖star B*σ*(A-B)‖ ≤ ‖B‖*‖σ‖*‖A-B‖ := by
    have h := (norm_mul_le (star B*σ) (A-B)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    rwa [norm_star] at h
  have h3 : ‖A-B‖*‖σ‖*‖A‖ ≤ ‖A-B‖*1*1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ (norm_nonneg _)) hA (norm_nonneg _) (by positivity)
  have h4 : ‖B‖*‖σ‖*‖A-B‖ ≤ 1*1*‖A-B‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hB hσ (norm_nonneg _) zero_le_one) (norm_nonneg _)
  rw [e]
  exact (norm_add_le _ _).trans (by linarith only [h1,h2,h3,h4])

private theorem comm_norm_le (y q : Reg (n+2)) (hq : ‖q‖ ≤ 1) : ‖y*q-q*y‖ ≤ 2*‖y‖ := by
  have h := (norm_sub_le (y*q) (q*y)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h1 := mul_le_mul_of_nonneg_left hq (norm_nonneg y)
  have h2 := mul_le_mul_of_nonneg_right hq (norm_nonneg y)
  linarith only [h,h1,h2]

/-- **One clean window.** If the terms of -H near s are within ε of the path
of 4m+2 bonds and tε ≤ 1/100, then at the dates m - 1 ≤ 2t ≤ m no unitary of
spread r, 16(r+2) ≤ m, is within 1/20 of exp(-itH) up to a phase. -/
theorem ballistic_window_floor (u : PathShell n) {m r p : ℕ} (s : Fin (n+2)) {ε t : ℝ}
    (hr : 16*(r+2) ≤ m) (hp : 4*m+2 ≤ p) (hs : s.val+(4*m+1)+1 ≤ n+1)
    (hgood : ‖coreHamiltonian (-u) s p-pathChain (shift s) (4*m+1)‖ ≤ ε)
    (ht1 : (m:ℝ)-1 ≤ 2*t) (ht2 : 2*t ≤ m) (hε : t*ε ≤ 1/100)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread r V) {z : ℂ}
    (hz : ‖z‖=1) : 1/20 < ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ := by
  by_contra hcon
  push Not at hcon
  have hm1 : (1:ℝ) ≤ m := by
    have h : 1 ≤ m := by omega
    exact_mod_cast h
  have ht0 : 0 ≤ t := by linarith only [ht1,hm1]
  obtain ⟨w,hw⟩ : ∃ w : PathShell n, w= -u := ⟨_,rfl⟩
  rw [←hw] at hgood
  obtain ⟨P,hP⟩ : ∃ P : Reg (n+2), P=pathChain (shift s) (4*m+1) := ⟨_,rfl⟩
  rw [←hP] at hgood
  obtain ⟨Rest,hRest⟩ : ∃ Rest : Reg (n+2),
      Rest=pathHamiltonianOnSites (probeCore s p)ᶜ w := ⟨_,rfl⟩
  -- the path acts inside the core, the remaining terms outside
  have hPsa : IsSelfAdjoint P := by
    rw [hP,←pathHamiltonian_refShell s hs]
    exact isSelfAdjoint_pathHamiltonian _
  have hRsa : IsSelfAdjoint Rest := by
    rw [hRest]
    exact isSelfAdjoint_pathHamiltonianOnSites _ w
  have hPsupp : IsSiteSupported (probeCore s p) P := by
    have h1 : IsSiteSupported (probeWindow s (4*m+1))
        (coreHamiltonian (refShell s (4*m+1)) s (4*m+1)) := coreHamiltonian_supported _ s _
    rw [coreHamiltonian_refShell s le_rfl hs,pathHamiltonian_refShell s hs,←hP] at h1
    have e : probeWindow s (4*m+1)=probeCore s (4*m+1+1) :=
      (Function.iterate_succ_apply' incidentSites (4*m+1) {s}).symm
    rw [e] at h1
    exact IsSiteSupported.mono (probeCore_mono s (by omega)) h1
  have hRsupp : IsSiteSupported (probeCore s p)ᶜ Rest := by
    rw [hRest]
    exact pathHamiltonianOnSites_isSiteSupported _ w
  have hsplit : pathHamiltonian w-(Rest+P)=coreHamiltonian w s p-P := by
    rw [hRest,coreHamiltonian]
    abel
  obtain ⟨W,hW⟩ : ∃ W : Reg (n+2), W=unitaryEvolution (pathHamiltonian w) t := ⟨_,rfl⟩
  obtain ⟨UR,hUR⟩ : ∃ UR : Reg (n+2), UR=unitaryEvolution Rest t := ⟨_,rfl⟩
  obtain ⟨UP,hUP⟩ : ∃ UP : Reg (n+2), UP=unitaryEvolution P t := ⟨_,rfl⟩
  have hfac : unitaryEvolution (Rest+P) t=UR*UP := by
    rw [hUR,hUP]
    exact unitaryEvolution_add_of_isSiteSupported_disjoint disjoint_compl_left hRsupp hPsupp t
  have hdist : ‖W-UR*UP‖ ≤ t*ε := by
    have h := norm_unitaryEvolution_sub_le (pathHamiltonian w) (Rest+P)
      (isSelfAdjoint_pathHamiltonian w) (hRsa.add hPsa) t
    rw [hsplit,abs_of_nonneg ht0,←hW,hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgood ht0)
  have hWu : W ∈ unitary (Reg (n+2)) := by
    rw [hW]
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian w) t
  have hURu : UR ∈ unitary (Reg (n+2)) := by
    rw [hUR]
    exact unitaryEvolution_mem_unitary hRsa t
  have hUPu : UP ∈ unitary (Reg (n+2)) := by
    rw [hUP]
    exact unitaryEvolution_mem_unitary hPsa t
  -- the exterior does not move the probe
  obtain ⟨σ,hσ⟩ : ∃ σ : Reg (n+2), σ=probe s 0 := ⟨_,rfl⟩
  have hσn : ‖σ‖=1 := by rw [hσ,norm_probe]
  have hURσ : Commute UR σ := by
    rw [hUR,hσ]
    exact commute_of_isSiteSupported_disjoint
      (Finset.disjoint_singleton_right.mpr fun h =>
        (Finset.mem_compl.mp h) (self_mem_probeCore s p))
      (isSiteSupported_unitaryEvolution hRsupp t) (probe_supported s 0)
  have hY : star (UR*UP)*σ*(UR*UP)=transported ((-Complex.I) • P) t σ := by
    rw [transported_probe _ _ hPsa,←hUP,star_mul]
    calc star UP*star UR*σ*(UR*UP)=star UP*(star UR*(σ*UR))*UP := by simp only [mul_assoc]
      _ = star UP*(star UR*(UR*σ))*UP := by rw [hURσ.eq]
      _ = star UP*(star UR*UR*σ)*UP := by simp only [mul_assoc]
      _ = star UP*σ*UP := by rw [Unitary.star_mul_self_of_mem hURu,one_mul]
  -- the wave has reached the detector
  have hx : ∀ i j, i ≤ 4*m+1+1 → j ≤ 4*m+1+1 → shift s i=shift s j → i=j := shift_injOn hs
  have hwave : IsPathWave (4*m+1+1) (pathWave (4*m+1+1)) := isPathWave_pathWave _
  have hsig := pathChain_signal hx hwave (m := r+1) (by omega) t
  rw [shift_zero,←hP] at hsig
  have htail : 1/64 ≤ ∑ k ∈ range (4*m+1+1+1),
      (if r+1 < k then pathWave (4*m+1+1) (2*t) k^2 else 0) :=
    IsPathWave.tail_mass (m := m) (c := pathWave (4*m+1+1)) hwave ht1 ht2 (r := r+1) (by omega)
  obtain ⟨Q,hQ⟩ : ∃ Q : Reg (n+2), Q=probe (shift s (r+1)) 0 := ⟨_,rfl⟩
  have hQn : ‖Q‖ ≤ 1 := by rw [hQ,norm_probe]
  obtain ⟨Y,hYd⟩ : ∃ Y : Reg (n+2), Y=transported ((-Complex.I) • P) t σ := ⟨_,rfl⟩
  have hsig' : 1/16 ≤ ‖Y*Q-Q*Y‖^2 := by
    rw [hYd,hQ,hσ]
    exact le_trans (by linarith only [htail]) hsig
  rw [←hYd] at hY
  -- the fit
  obtain ⟨U,hU⟩ : ∃ U : Reg (n+2), U=unitaryEvolution (pathHamiltonian u) t := ⟨_,rfl⟩
  rw [←hU] at hcon
  have hUu : U ∈ unitary (Reg (n+2)) := by
    rw [hU]
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have hWU : W=star U := by
    rw [hW,hw,hU,show pathHamiltonian (-u)= -pathHamiltonian u from (pathHamiltonianLM n).map_neg u,
      ←EigenlineSignals.adjoint_evolution ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ t]
    simp only [unitaryEvolution,smul_neg,neg_smul,neg_neg]
  have hVV' : V*star V=1 := Unitary.mul_star_self_of_mem hV
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hUn : ‖star U‖=1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary hUu
  have hzVn : ‖z • V‖=1 := CStarRing.norm_of_mem_unitary (phase_smul_unitary hV hz)
  have hmove : ‖U*σ*star U-V*σ*star V‖ ≤ 2*(1/20) := by
    have e2 : (z • V)*σ*star (z • V)=V*σ*star V := by
      rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
    have e : U*σ*star U-V*σ*star V=(U-z • V)*σ*star U+(z • V)*σ*star (U-z • V) := by
      rw [←e2,star_sub]
      noncomm_ring
    have h1 : ‖(U-z • V)*σ*star U‖ ≤ 1/20 := by
      have h := (norm_mul_le ((U-z • V)*σ) (star U)).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hUn,hσn,mul_one,mul_one] at h
      exact h.trans hcon
    have h2 : ‖(z • V)*σ*star (U-z • V)‖ ≤ 1/20 := by
      have h := (norm_mul_le ((z • V)*σ) (star (U-z • V))).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hzVn,hσn,mul_one,one_mul,norm_star] at h
      exact h.trans hcon
    rw [e]
    exact (norm_add_le _ _).trans (by linarith only [h1,h2])
  have hXY : ‖U*σ*star U-Y‖ ≤ 2*(t*ε) := by
    have h := conj_sub_le (A := W) (B := UR*UP) (σ := σ)
      (CStarRing.norm_of_mem_unitary hWu).le
      (CStarRing.norm_of_mem_unitary (mul_mem hURu hUPu)).le hσn.le
    rw [hY,hWU,star_star] at h
    rw [hWU] at hdist
    linarith only [h,hdist]
  -- V σ V* stays within distance r of s
  have hZQ : Commute (V*σ*star V) Q := by
    rw [hσ,hQ]
    refine commute_of_isSiteSupported_disjoint ?_
      (hspread {s} (probe s 0) (probe_supported s 0)) (probe_supported _ _)
    refine Finset.disjoint_singleton_right.mpr fun hmem => ?_
    obtain ⟨s',hs',h2,h3⟩ := mem_thicken.mp hmem
    rw [mem_singleton] at hs'
    rw [hs',shift_val (by omega)] at h2
    omega
  obtain ⟨Z,hZ⟩ : ∃ Z : Reg (n+2), Z=V*σ*star V := ⟨_,rfl⟩
  rw [←hZ] at hZQ hmove
  have hYZ : ‖Y-Z‖ ≤ 2*(t*ε)+2*(1/20) := by
    have h := norm_sub_le_norm_sub_add_norm_sub Y (U*σ*star U) Z
    rw [norm_sub_rev Y (U*σ*star U)] at h
    linarith only [h,hXY,hmove]
  have hcomm : Y*Q-Q*Y=(Y-Z)*Q-Q*(Y-Z) := by
    rw [sub_mul,mul_sub,hZQ.eq]
    abel
  have hA : ‖Y*Q-Q*Y‖ ≤ 6/25 := by
    rw [hcomm]
    linarith only [comm_norm_le (Y-Z) Q hQn,hYZ,hε]
  have hB := mul_self_le_mul_self (norm_nonneg (Y*Q-Q*Y)) hA
  rw [pow_two] at hsig'
  linarith only [hsig',hB]

#print axioms ballistic_window_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
