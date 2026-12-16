import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.LocalMoves
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.LetterFrontier

/-!
# Two truncated probes meeting at one site

Let s be a site of the chain and put z = s+r+1, y = s+2r+2. Let A and B be the
truncated probes of σ⁰_s and σ¹_y (the probes evolved by the terms of the chain
meeting the sites within p ≥ r steps of s, resp. y), and let M bound the norm of
these terms. Their Taylor terms of order ≤ r act within distance r of s, resp.
y, hence off z, so the parts of A and B acting at z are of order t^(r+1):

  ‖Δ_z A‖, ‖Δ_z B‖ ≤ 2 (2Mt)^(r+1)/(r+1)!.

If both truncated chains are within ε of the path of 2r+2 bonds σ¹σ⁰ from s to
y and M = 2r+2+ε, then with c = t^(r+1)/(r+1)!, g = 2(2M)^(r+1),
d = (r+1)(2M)^(r+1)·2ε and e = 2(2Mt)^(r+2)/(r+2)!

  ‖[Δ_z A, Δ_z B]‖ ≥ c² (2^(2r+3) - 8dg) - 4cge - 2e²:

the order r+1 terms are within d of those of the path, where the two frontier
words meet at z with anticommuting letters.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private iter_norm from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.RangeLocality
open private skew_of_selfAdjoint from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

section Commutators

private theorem norm_comm_le (X Y : Reg (n+2)) : ‖X*Y-Y*X‖ ≤ 2*‖X‖*‖Y‖ := by
  have h := (norm_sub_le (X*Y) (Y*X)).trans (add_le_add (norm_mul_le X Y) (norm_mul_le Y X))
  linarith only [h, mul_comm ‖X‖ ‖Y‖]

/-- Perturbing both entries of a commutator. -/
private theorem comm_perturb (U V U' V' : Reg (n+2)) :
    ‖U'*V'-V'*U'‖-2*‖U-U'‖*‖V‖-2*‖U'‖*‖V-V'‖ ≤ ‖U*V-V*U‖ := by
  have e : U'*V'-V'*U' = (U*V-V*U)-((U-U')*V-V*(U-U'))-(U'*(V-V')-(V-V')*U') := by
    noncomm_ring
  have h1 := norm_comm_le (U-U') V
  have h2 := norm_comm_le U' (V-V')
  have h3 := norm_sub_le ((U*V-V*U)-((U-U')*V-V*(U-U'))) (U'*(V-V')-(V-V')*U')
  have h4 := norm_sub_le (U*V-V*U) ((U-U')*V-V*(U-U'))
  rw [← e] at h3
  linarith only [h1, h2, h3, h4]

/-- The commutator of two leading terms c U, c V with errors E, F. -/
private theorem comm_leading (U V E F : Reg (n+2)) {c : ℝ} (hc : 0 ≤ c) :
    c^2*‖U*V-V*U‖-2*c*(‖U‖*‖F‖+‖E‖*‖V‖)-2*‖E‖*‖F‖ ≤
      ‖(c • U+E)*(c • V+F)-(c • V+F)*(c • U+E)‖ := by
  have e : (c • U+E)*(c • V+F)-(c • V+F)*(c • U+E) =
      (c^2) • (U*V-V*U)+(c • ((U*F-F*U)+(E*V-V*E))+(E*F-F*E)) := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add,
      pow_two]
    abel
  rw [e]
  have h1 := norm_sub_norm_le ((c^2) • (U*V-V*U)) (-(c • ((U*F-F*U)+(E*V-V*E))+(E*F-F*E)))
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 := norm_add_le (c • ((U*F-F*U)+(E*V-V*E))) (E*F-F*E)
  rw [norm_smul, Real.norm_of_nonneg hc] at h2
  have h3 := norm_add_le (U*F-F*U) (E*V-V*E)
  have h4 := norm_comm_le U F
  have h5 := norm_comm_le E V
  have h6 := norm_comm_le E F
  have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h4 h5)) hc
  linarith only [h1, h2, h7, h6]

end Commutators

section Probe
variable (w : PathShell n) (s : Fin (n+2)) (α : Fin 3) (p : ℕ)

/-- Taylor remainder of a truncated probe. -/
theorem localProbe_taylor {M t : ℝ} (hM : ‖coreHamiltonian w s p‖ ≤ M) (ht : 0 ≤ t) (m : ℕ) :
    ‖localProbe w s α p t-bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s α) m t‖ ≤
      (2*M*t)^m/(m.factorial:ℝ) := by
  have hflow : localProbe w s α p t =
      transported ((-Complex.I) • coreHamiltonian w s p) t (probe s α) := by
    rw [transported_probe _ _ (coreHamiltonian_selfAdjoint w s p)]
    rfl
  have hb : ‖(-Complex.I) • coreHamiltonian w s p‖ ≤ M := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hM
  have hT := conj_taylor_remainder _ (skew_of_selfAdjoint (coreHamiltonian_selfAdjoint w s p)) m
    (probe s α) t ht
  have hiter : ‖(bracketStep ((-Complex.I) • coreHamiltonian w s p))^[m] (probe s α)‖ ≤
      (2*M)^m := by
    have h := iter_norm ((-Complex.I) • coreHamiltonian w s p) (probe s α) m
    rw [norm_probe, mul_one] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) _)
  rw [hflow]
  calc _ ≤ t^m/(m.factorial:ℝ)*
        ‖(bracketStep ((-Complex.I) • coreHamiltonian w s p))^[m] (probe s α)‖ := hT
    _ ≤ t^m/(m.factorial:ℝ)*(2*M)^m := mul_le_mul_of_nonneg_left hiter (by positivity)
    _ = (2*M*t)^m/(m.factorial:ℝ) := by
      rw [mul_pow]
      ring

variable {s α p}

/-- The Taylor terms of order ≤ r act within distance r of s. -/
private theorem siteActive_low {r : ℕ} (hrp : r ≤ p) {z : Fin (n+2)}
    (hz : ∀ k, k ≤ r → z ∉ probeCore s k) (t : ℝ) :
    ∑ k ∈ range (r+1), siteActive z ((t^k/(k.factorial:ℝ)) •
      (bracketStep ((-Complex.I) • coreHamiltonian w s p))^[k] (probe s α)) = 0 :=
  sum_eq_zero fun k hk => by
    have hk' := mem_range.mp hk
    rw [LinearMap.map_smul_of_tower,
      siteActive_of_supported (iter_bracket_supported w s α p k (by omega)) (hz k (by omega)),
      smul_zero]

/-- The active part at z is that of the remainder of order r+1. -/
theorem siteActive_localProbe_eq {r : ℕ} (hrp : r ≤ p) {z : Fin (n+2)}
    (hz : ∀ k, k ≤ r → z ∉ probeCore s k) (t : ℝ) :
    siteActive z (localProbe w s α p t) = siteActive z
      (localProbe w s α p t-bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s α) (r+1) t) := by
  rw [map_sub, bracketTaylor, map_sum, siteActive_low w hrp hz t, sub_zero]

/-- The active part at z splits into the order r+1 term and a remainder. -/
theorem siteActive_localProbe_split {r : ℕ} (hrp : r ≤ p) {z : Fin (n+2)}
    (hz : ∀ k, k ≤ r → z ∉ probeCore s k) (t : ℝ) :
    siteActive z (localProbe w s α p t) =
      (t^(r+1)/((r+1).factorial:ℝ)) •
        siteActive z ((bracketStep ((-Complex.I) • coreHamiltonian w s p))^[r+1] (probe s α))+
      siteActive z (localProbe w s α p t-
        bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s α) (r+2) t) := by
  rw [map_sub, bracketTaylor, sum_range_succ, map_add, map_sum, siteActive_low w hrp hz t,
    zero_add, LinearMap.map_smul_of_tower]
  abel

/-- **The active part at z is small.** -/
theorem norm_siteActive_localProbe_le {r : ℕ} (hrp : r ≤ p) {z : Fin (n+2)}
    (hz : ∀ k, k ≤ r → z ∉ probeCore s k) {M t : ℝ} (hM : ‖coreHamiltonian w s p‖ ≤ M)
    (ht : 0 ≤ t) :
    ‖siteActive z (localProbe w s α p t)‖ ≤ 2*((2*M*t)^(r+1)/((r+1).factorial:ℝ)) := by
  rw [siteActive_localProbe_eq w hrp hz t]
  exact (norm_siteActive_le z _).trans
    (mul_le_mul_of_nonneg_left (localProbe_taylor w s α p hM ht (r+1)) (by norm_num))

end Probe

section Signal
variable (w : PathShell n) (s : Fin (n+2)) (p r : ℕ)

/-- z = s+r+1 is beyond distance r of s. -/
theorem mid_not_mem_left (hs : s.val+2*r+2 ≤ n+1) :
    ∀ k, k ≤ r → shift s (r+1) ∉ probeCore s k := fun k hk hmem => by
  have h1 := (probeCore_range s k hmem).2
  rw [shift_val (by omega)] at h1
  omega

/-- z = s+r+1 is beyond distance r of y = s+2r+2. -/
theorem mid_not_mem_right (hs : s.val+2*r+2 ≤ n+1) :
    ∀ k, k ≤ r → shift s (r+1) ∉ probeCore (shift s (2*r+2)) k := fun k hk hmem => by
  have h1 := (probeCore_range _ k hmem).1
  rw [shift_val (by omega), shift_val (by omega)] at h1
  omega

/-- **Signal of two probes meeting at z.** -/
theorem two_sided_signal (hrp : r ≤ p) (hs : s.val+2*r+2 ≤ n+1) {ε t M : ℝ} (ht : 0 ≤ t)
    (hMd : M = 2*(r:ℝ)+2+ε)
    (hgx : ‖coreHamiltonian w s p-pathChain (shift s) (2*r+1)‖ ≤ ε)
    (hgy : ‖coreHamiltonian w (shift s (2*r+2)) p-pathChain (shift s) (2*r+1)‖ ≤ ε) :
    (t^(r+1)/((r+1).factorial:ℝ))^2*
        (2^(2*r+3)-8*(((r:ℝ)+1)*(2*M)^(r+1)*(2*ε))*(2*(2*M)^(r+1)))-
      4*(t^(r+1)/((r+1).factorial:ℝ))*(2*(2*M)^(r+1))*
        (2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)))-
      2*(2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)))^2 ≤
    ‖siteActive (shift s (r+1)) (localProbe w s 0 p t)*
        siteActive (shift s (r+1)) (localProbe w (shift s (2*r+2)) 1 p t)-
      siteActive (shift s (r+1)) (localProbe w (shift s (2*r+2)) 1 p t)*
        siteActive (shift s (r+1)) (localProbe w s 0 p t)‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hgx
  have hR0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hM1 : 1 ≤ 2*M := by linarith only [hMd, hR0, hε0]
  have hM0 : 0 ≤ M := by linarith only [hM1]
  obtain ⟨y, hyd⟩ : ∃ y : Fin (n+2), y = shift s (2*r+2) := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : Fin (n+2), z = shift s (r+1) := ⟨_, rfl⟩
  have hzx := mid_not_mem_left s r hs
  have hzy := mid_not_mem_right s r hs
  rw [← hyd, ← hzd] at hzy ⊢
  rw [← hzd] at hzx
  rw [← hyd] at hgy
  -- the generators
  obtain ⟨P, hPd⟩ : ∃ P : Reg (n+2), P = pathChain (shift s) (2*r+1) := ⟨_, rfl⟩
  rw [← hPd] at hgx hgy
  have hPn : ‖P‖ ≤ 2*(r:ℝ)+2 := by
    have h := norm_pathChain_le (x := shift s) (R := 2*r+1)
    rw [hPd]
    push_cast at h
    linarith only [h]
  have hcore (v : Fin (n+2)) (hv : ‖coreHamiltonian w v p-P‖ ≤ ε) : ‖coreHamiltonian w v p‖ ≤ M := by
    have h := norm_add_le P (coreHamiltonian w v p-P)
    rw [add_sub_cancel] at h
    linarith only [h, hPn, hv, hMd]
  have hgen (Q : Reg (n+2)) (hQ : ‖Q‖ ≤ M) : ‖(-Complex.I) • Q‖ ≤ M := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hQ
  have hdiff (v : Fin (n+2)) (hv : ‖coreHamiltonian w v p-P‖ ≤ ε) :
      ‖(-Complex.I) • coreHamiltonian w v p-(-Complex.I) • P‖ ≤ ε := by
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hv
  have hP' : ‖(-Complex.I) • P‖ ≤ M := hgen P (by linarith only [hPn, hMd, hε0])
  -- leading terms and their distances to those of the path
  obtain ⟨Y, hYd⟩ : ∃ Y : Reg (n+2),
      Y = (bracketStep ((-Complex.I) • coreHamiltonian w s p))^[r+1] (probe s 0) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : Reg (n+2),
      Z = (bracketStep ((-Complex.I) • coreHamiltonian w y p))^[r+1] (probe y 1) := ⟨_, rfl⟩
  obtain ⟨Y', hY'd⟩ : ∃ Y' : Reg (n+2),
      Y' = (bracketStep ((-Complex.I) • P))^[r+1] (probe s 0) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'd⟩ : ∃ Z' : Reg (n+2),
      Z' = (bracketStep ((-Complex.I) • P))^[r+1] (probe y 1) := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = 2*(2*M)^(r+1) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = ((r:ℝ)+1)*(2*M)^(r+1)*(2*ε) := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e : ℝ, e = 2*((2*M*t)^(r+2)/((r+2).factorial:ℝ)) := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = t^(r+1)/((r+1).factorial:ℝ) := ⟨_, rfl⟩
  rw [← hgd, ← hdd, ← hed, ← hcd]
  have hc0 : 0 ≤ c := by
    rw [hcd]
    positivity
  have hg0 : 0 ≤ g := by
    rw [hgd]
    positivity
  have hiter (Q X : Reg (n+2)) (hQ : ‖Q‖ ≤ M) (hX : ‖X‖ = 1) :
      ‖siteActive z ((bracketStep Q)^[r+1] X)‖ ≤ g := by
    have h := iter_norm Q X (r+1)
    rw [hX, mul_one] at h
    have h2 := h.trans (pow_le_pow_left₀ (by positivity) (show 2*‖Q‖ ≤ 2*M by linarith only [hQ]) (r+1))
    have h3 := norm_siteActive_le z ((bracketStep Q)^[r+1] X)
    rw [hgd]
    linarith only [h2, h3]
  have hU : ‖siteActive z Y‖ ≤ g := by
    rw [hYd]
    exact hiter _ _ (hgen _ (hcore s hgx)) (norm_probe s 0)
  have hV : ‖siteActive z Z‖ ≤ g := by
    rw [hZd]
    exact hiter _ _ (hgen _ (hcore y hgy)) (norm_probe y 1)
  have hU' : ‖siteActive z Y'‖ ≤ g := by
    rw [hY'd]
    exact hiter _ _ hP' (norm_probe s 0)
  have hsub (Q X : Reg (n+2)) (hQ : ‖Q‖ ≤ M) (hQP : ‖Q-(-Complex.I) • P‖ ≤ ε) (hX : ‖X‖ = 1) :
      ‖siteActive z ((bracketStep Q)^[r+1] X)-siteActive z ((bracketStep ((-Complex.I) • P))^[r+1] X)‖ ≤
        2*d := by
    have h := iter_bracket_sub_le Q ((-Complex.I) • P) X hQ hP' hM1 hQP (r+1)
    rw [hX, mul_one] at h
    push_cast at h
    rw [← map_sub]
    have h3 := norm_siteActive_le z ((bracketStep Q)^[r+1] X-(bracketStep ((-Complex.I) • P))^[r+1] X)
    rw [hdd]
    linarith only [h, h3]
  have hUU : ‖siteActive z Y-siteActive z Y'‖ ≤ 2*d := by
    rw [hYd, hY'd]
    exact hsub _ _ (hgen _ (hcore s hgx)) (hdiff s hgx) (norm_probe s 0)
  have hVV : ‖siteActive z Z-siteActive z Z'‖ ≤ 2*d := by
    rw [hZd, hZ'd]
    exact hsub _ _ (hgen _ (hcore y hgy)) (hdiff y hgy) (norm_probe y 1)
  -- the path: two frontier words meet at z
  have hmeet : ‖siteActive z Y'*siteActive z Z'-siteActive z Z'*siteActive z Y'‖ = 2^(2*r+3) := by
    have h := norm_meeting_commutator (x := shift s) (r := r) (fun i j hi hj hij =>
      shift_injOn (R := 2*r+1) (by omega) i j (by omega) (by omega) hij)
    have hlc : letterChain (shift s) (2*r+1) 1 0 = P := by
      rw [hPd]
      rfl
    rw [hlc, shift_zero, ← hyd, ← hzd] at h
    rw [hY'd, hZ'd]
    exact h
  -- the Taylor splits
  have hA := siteActive_localProbe_split w (α := 0) hrp hzx t
  have hB := siteActive_localProbe_split w (α := 1) hrp hzy t
  rw [← hYd, ← hcd] at hA
  rw [← hZd, ← hcd] at hB
  have hE : ‖siteActive z (localProbe w s 0 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s 0) (r+2) t)‖ ≤ e := by
    have h := localProbe_taylor w s 0 p (hcore s hgx) ht (r+2)
    have h3 := norm_siteActive_le z (localProbe w s 0 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s 0) (r+2) t)
    rw [hed]
    linarith only [h, h3]
  have hF : ‖siteActive z (localProbe w y 1 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w y p) (probe y 1) (r+2) t)‖ ≤ e := by
    have h := localProbe_taylor w y 1 p (hcore y hgy) ht (r+2)
    have h3 := norm_siteActive_le z (localProbe w y 1 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w y p) (probe y 1) (r+2) t)
    rw [hed]
    linarith only [h, h3]
  rw [hA, hB]
  obtain ⟨E, hEd⟩ : ∃ E : Reg (n+2), E = siteActive z (localProbe w s 0 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w s p) (probe s 0) (r+2) t) := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : Reg (n+2), F = siteActive z (localProbe w y 1 p t-
      bracketTaylor ((-Complex.I) • coreHamiltonian w y p) (probe y 1) (r+2) t) := ⟨_, rfl⟩
  rw [← hEd, ← hFd]
  rw [← hEd] at hE
  rw [← hFd] at hF
  have h1 := comm_leading (siteActive z Y) (siteActive z Z) E F hc0
  have h2 := comm_perturb (siteActive z Y) (siteActive z Z) (siteActive z Y') (siteActive z Z')
  rw [hmeet] at h2
  have hd0 : 0 ≤ d := by
    rw [hdd]
    positivity
  have he0 : 0 ≤ e := (norm_nonneg _).trans hE
  have k1 : ‖siteActive z Y-siteActive z Y'‖*‖siteActive z Z‖ ≤ (2*d)*g :=
    mul_le_mul hUU hV (norm_nonneg _) (by positivity)
  have k2 : ‖siteActive z Y'‖*‖siteActive z Z-siteActive z Z'‖ ≤ g*(2*d) :=
    mul_le_mul hU' hVV (norm_nonneg _) hg0
  have k3 : 2^(2*r+3)-8*d*g ≤ ‖siteActive z Y*siteActive z Z-siteActive z Z*siteActive z Y‖ := by
    linarith only [h2, k1, k2]
  have k4 := mul_le_mul_of_nonneg_left k3 (sq_nonneg c)
  have k5 : ‖siteActive z Y‖*‖F‖ ≤ g*e := mul_le_mul hU hF (norm_nonneg _) hg0
  have k6 : ‖E‖*‖siteActive z Z‖ ≤ e*g := mul_le_mul hE hV (norm_nonneg _) he0
  have k7 : ‖E‖*‖F‖ ≤ e*e := mul_le_mul hE hF (norm_nonneg _) he0
  have k8 := mul_le_mul_of_nonneg_left (add_le_add k5 k6) hc0
  have k9 : c^2*(2^(2*r+3)-8*d*g)-4*c*g*e-2*e^2 ≤
      c^2*‖siteActive z Y*siteActive z Z-siteActive z Z*siteActive z Y‖-
        2*c*(‖siteActive z Y‖*‖F‖+‖E‖*‖siteActive z Z‖)-2*‖E‖*‖F‖ := by
    nlinarith only [k4, k8, k7]
  exact k9.trans h1

end Signal

#print axioms norm_siteActive_localProbe_le
#print axioms two_sided_signal
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
