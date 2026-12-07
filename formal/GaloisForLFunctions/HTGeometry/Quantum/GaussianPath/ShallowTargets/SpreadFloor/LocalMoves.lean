import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.ReflectionSignals
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ConjugationTaylor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.FrontierWord

/-!
# A unitary of spread R near the evolution: few sites where signals pass R

Let U = exp(-itH) for a nearest-neighbour chain H and let V be a unitary of
spread R with ‖U - zV‖ ≤ ρ ≤ 2/5 for a phase z. For a site s the reflection
V σ⁰_s V* acts within distance R of s, while U σ⁰_s U* is within 2(2Mt)^p of a
reflection c_s acting within distance p+1, the probe evolved by the terms of
-H meeting the sites within p steps of s (M bounds their norm).

Call s good when these terms are within ε of the path of bonds
σ¹_{s+j} σ⁰_{s+j+1}, j ≤ R. The Taylor expansion of c_s to order R+1 has
remainder (2Mt)^(R+2)/(R+2)!; its terms of order ≤ R act within distance R of
s, and the term of order R+1 is within (R+1)(2M)^(R+1)·2ε of that of the path,
whose commutator with σ¹_{s+R+1} has norm 2^(R+2). As V σ⁰_s V* commutes with
σ¹_{s+R+1}, the reflection moves by at least

  τ = t^(R+1)/(R+1)! · (2^(R+1) - 2(R+1)(2M)^(R+1) ε) - (2Mt)^(R+2)/(R+2)!.

Moves of reflections on disjoint windows add up, so for good sites pairwise
at distance at least 2p+3,

  (1 - ρ²/2) · #sites · τ ≤ 3π².
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private discard_exterior bracket_support from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.Propagation.FinitePatch
open private conjugate_difference from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.InteractionPicture
open private iter_norm from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.RangeLocality
open private skew_of_selfAdjoint from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
open private phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

/-- The site j steps to the right of s, stopped at the end of the chain. -/
def shift (s : Fin (n+2)) (j : ℕ) : Fin (n+2) := ⟨min (s.val+j) (n+1),by omega⟩

theorem shift_val {s : Fin (n+2)} {j : ℕ} (h : s.val+j ≤ n+1) : (shift s j).val=s.val+j :=
  min_eq_left h

theorem shift_zero (s : Fin (n+2)) : shift s 0=s :=
  Fin.ext (shift_val (by
    have := s.isLt
    omega))

theorem shift_injOn {s : Fin (n+2)} {R : ℕ} (hs : s.val+R+1 ≤ n+1) (i j : ℕ) (hi : i ≤ R+1)
    (hj : j ≤ R+1) (h : shift s i=shift s j) : i=j := by
  have h' := congrArg Fin.val h
  rw [shift_val (by omega),shift_val (by omega)] at h'
  omega

private theorem commutator_norm_le (y σ : Reg (n+2)) (hσ : ‖σ‖ ≤ 1) : ‖y*σ-σ*y‖ ≤ 2*‖y‖ := by
  have h := (norm_sub_le (y*σ) (σ*y)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h1 := mul_le_mul_of_nonneg_left hσ (norm_nonneg y)
  have h2 := mul_le_mul_of_nonneg_right hσ (norm_nonneg y)
  linarith only [h,h1,h2]

section Brackets
variable (w : PathShell n) (s : Fin (n+2)) (α : Fin 3) (p : ℕ)

theorem probeCore_mono {i j : ℕ} (h : i ≤ j) : probeCore s i ⊆ probeCore s j := by
  have hm : Monotone (fun i => probeCore s i) := monotone_nat_of_le_succ fun i => by
    change incidentSites^[i] {s} ⊆ incidentSites^[i+1] {s}
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  exact hm h

private theorem iter_supported_aux : ∀ i, i ≤ p →
    IsSiteSupported (incidentSites^[i] {s})
      ((bracketStep (incidentGenerator w (probeCore s p)))^[i] (probe s α))
  | 0, _ => probe_supported s α
  | i+1, hi => by
    have h := iter_supported_aux i (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ←discard_exterior w (probeCore s p)
        (IsSiteSupported.mono (probeCore_mono s (show i ≤ p by omega)) h)]
    exact bracket_support w _ h

/-- The i-th nested bracket of the truncated chain acts within i steps of the probe. -/
theorem iter_bracket_supported (i : ℕ) (hi : i ≤ p) :
    IsSiteSupported (probeCore s i)
      ((bracketStep ((-Complex.I) • coreHamiltonian w s p))^[i] (probe s α)) :=
  iter_supported_aux w s α p i hi

/-- On the first p nested brackets the whole chain acts as the truncated one. -/
theorem bracket_same (i : ℕ) (hi : i < p) :
    bracketStep ((-Complex.I) • pathHamiltonian w)
        ((bracketStep ((-Complex.I) • coreHamiltonian w s p))^[i] (probe s α))=
      bracketStep ((-Complex.I) • coreHamiltonian w s p)
        ((bracketStep ((-Complex.I) • coreHamiltonian w s p))^[i] (probe s α)) :=
  discard_exterior w (probeCore s p)
    (IsSiteSupported.mono (probeCore_mono s hi.le) (iter_bracket_supported w s α p i hi.le))

/-- **Truncation error in terms of the truncated chain alone.** -/
theorem localProbe_error_of_norm {M : ℝ} (hM : ‖coreHamiltonian w s p‖ ≤ M) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖star (unitaryEvolution (pathHamiltonian w) t)*probe s α*
        unitaryEvolution (pathHamiltonian w) t-localProbe w s α p t‖ ≤ 2*(2*M*t)^p := by
  have ha := skew_of_selfAdjoint (isSelfAdjoint_pathHamiltonian w)
  have hb := skew_of_selfAdjoint (coreHamiltonian_selfAdjoint w s p)
  have h := conjugate_difference _ _ ha hb p (probe s α) (bracket_same w s α p) t ht
  change ‖transported ((-Complex.I) • pathHamiltonian w) t (probe s α)-
    transported ((-Complex.I) • coreHamiltonian w s p) t (probe s α)‖ ≤ _ at h
  rw [transported_probe _ _ (isSelfAdjoint_pathHamiltonian w),
    transported_probe _ _ (coreHamiltonian_selfAdjoint w s p)] at h
  have hn := iter_norm ((-Complex.I) • coreHamiltonian w s p) (probe s α) p
  rw [norm_probe,mul_one,norm_smul,norm_neg,Complex.norm_I,one_mul] at hn
  have hpow : (2*‖coreHamiltonian w s p‖)^p ≤ (2*M)^p :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hM]) p
  have h2 := mul_le_mul_of_nonneg_right (hn.trans hpow) (pow_nonneg ht p)
  unfold localProbe
  calc _ ≤ 2*‖(bracketStep ((-Complex.I) • coreHamiltonian w s p))^[p] (probe s α)‖*t^p := h
    _ ≤ 2*((2*M)^p*t^p) := by linarith only [h2]
    _ = 2*(2*M*t)^p := by rw [←mul_pow]

end Brackets

section GoodSite
variable (w : PathShell n) (s : Fin (n+2)) (p R : ℕ)

/-- **Signal past distance R.** If the terms of the chain near s are within ε
of the path of bonds, the truncated probe at s fails to commute with σ¹ at
distance R+1 by the order-(R+1) term of its Taylor expansion. -/
theorem localProbe_commutator_ge (hRp : R ≤ p) (hs : s.val+R+1 ≤ n+1) {ε t : ℝ} (ht : 0 ≤ t)
    (hgood : ‖coreHamiltonian w s p-pathChain (shift s) R‖ ≤ ε) :
    t^(R+1)/((R+1).factorial:ℝ)*(2^(R+2)-4*((R:ℝ)+1)*(2*((R:ℝ)+1+ε))^(R+1)*ε)-
        2*((2*((R:ℝ)+1+ε)*t)^(R+2)/((R+2).factorial:ℝ)) ≤
      ‖localProbe w s 0 p t*probe (shift s (R+1)) 1-
        probe (shift s (R+1)) 1*localProbe w s 0 p t‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hgood
  obtain ⟨M,hMd⟩ : ∃ M : ℝ, M=(R:ℝ)+1+ε := ⟨_,rfl⟩
  rw [←hMd]
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hM0 : 0 ≤ M := by linarith only [hMd,hR0,hε0]
  have hM1 : 1 ≤ 2*M := by linarith only [hMd,hR0,hε0]
  have hflow : localProbe w s 0 p t=
      transported ((-Complex.I) • coreHamiltonian w s p) t (probe s 0) := by
    rw [transported_probe _ _ (coreHamiltonian_selfAdjoint w s p)]
    rfl
  have hfront : ‖(bracketStep ((-Complex.I) • pathChain (shift s) R))^[R+1] (probe s 0)*
      probe (shift s (R+1)) 1-probe (shift s (R+1)) 1*
        (bracketStep ((-Complex.I) • pathChain (shift s) R))^[R+1] (probe s 0)‖=2^(R+2) := by
    have h := norm_frontier_commutator (x := shift s) (R := R) (shift_injOn hs)
    rw [shift_zero] at h
    exact h
  have hlow (k : ℕ) (hk : k ≤ R) :
      Commute ((bracketStep ((-Complex.I) • coreHamiltonian w s p))^[k] (probe s 0))
        (probe (shift s (R+1)) 1) := by
    refine commute_of_isSiteSupported_disjoint ?_
      (iter_bracket_supported w s 0 p k (hk.trans hRp)) (probe_supported _ _)
    refine Finset.disjoint_singleton_right.mpr fun hmem => ?_
    have h1 := (probeCore_range s k hmem).2
    rw [shift_val (by omega)] at h1
    omega
  have hbskew := skew_of_selfAdjoint (coreHamiltonian_selfAdjoint w s p)
  obtain ⟨b,hbd⟩ : ∃ b : Reg (n+2), b=(-Complex.I) • coreHamiltonian w s p := ⟨_,rfl⟩
  obtain ⟨b',hbd'⟩ : ∃ b' : Reg (n+2), b'=(-Complex.I) • pathChain (shift s) R := ⟨_,rfl⟩
  obtain ⟨σ,hσd⟩ : ∃ σ : Reg (n+2), σ=probe (shift s (R+1)) 1 := ⟨_,rfl⟩
  rw [←hbd] at hflow hlow hbskew
  rw [←hbd',←hσd] at hfront
  rw [←hσd] at hlow ⊢
  have hσ1 : ‖σ‖ ≤ 1 := by rw [hσd,norm_probe]
  have hbb : ‖b-b'‖ ≤ ε := by
    rw [hbd,hbd',←smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact hgood
  have hb' : ‖b'‖ ≤ M := by
    rw [hbd',norm_smul,norm_neg,Complex.norm_I,one_mul]
    linarith only [norm_pathChain_le (x := shift s) (R := R),hε0,hMd]
  have hb : ‖b‖ ≤ M := by
    have h := norm_add_le b' (b-b')
    rw [show b'+(b-b')=b by abel] at h
    have h' : ‖b'‖ ≤ (R:ℝ)+1 := by
      rw [hbd',norm_smul,norm_neg,Complex.norm_I,one_mul]
      exact norm_pathChain_le
    linarith only [h,h',hbb,hMd]
  -- Taylor remainder
  have hT := conj_taylor_remainder b hbskew (R+2) (probe s 0) t ht
  have hiter : ‖(bracketStep b)^[R+2] (probe s 0)‖ ≤ (2*M)^(R+2) := by
    have h := iter_norm b (probe s 0) (R+2)
    rw [norm_probe,mul_one] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) _)
  obtain ⟨Rem,hRem⟩ : ∃ Rem : Reg (n+2),
      Rem=transported b t (probe s 0)-bracketTaylor b (probe s 0) (R+2) t := ⟨_,rfl⟩
  rw [←hRem] at hT
  have hRemn : ‖Rem‖ ≤ (2*M*t)^(R+2)/((R+2).factorial:ℝ) := by
    have h := hT.trans (mul_le_mul_of_nonneg_left hiter (by positivity))
    calc ‖Rem‖ ≤ t^(R+2)/((R+2).factorial:ℝ)*(2*M)^(R+2) := h
      _ = _ := by
        rw [mul_pow]
        ring
  obtain ⟨Y,hY⟩ : ∃ Y : Reg (n+2), Y=(bracketStep b)^[R+1] (probe s 0) := ⟨_,rfl⟩
  obtain ⟨Y',hY'⟩ : ∃ Y' : Reg (n+2), Y'=(bracketStep b')^[R+1] (probe s 0) := ⟨_,rfl⟩
  -- the Taylor polynomial meets the far site only through its last term
  have hpoly : bracketTaylor b (probe s 0) (R+2) t*σ-σ*bracketTaylor b (probe s 0) (R+2) t=
      (t^(R+1)/((R+1).factorial:ℝ)) • (Y*σ-σ*Y) := by
    rw [bracketTaylor,sum_range_succ,←hY,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
    have hz : ∑ k ∈ range (R+1), (t^k/(k.factorial:ℝ)) • (bracketStep b)^[k] (probe s 0)*σ=
        ∑ k ∈ range (R+1), σ*((t^k/(k.factorial:ℝ)) • (bracketStep b)^[k] (probe s 0)) :=
      sum_congr rfl fun k hk => by
        rw [smul_mul_assoc,mul_smul_comm,(hlow k (by
          have := mem_range.mp hk
          omega)).eq]
    rw [hz,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  -- comparison with the path of bonds
  have hΔ := iter_bracket_sub_le b b' (probe s 0) hb hb' hM1 hbb (R+1)
  rw [norm_probe,mul_one,←hY,←hY'] at hΔ
  push_cast at hΔ
  rw [←hY'] at hfront
  have hmain : 2^(R+2)-2*(((R:ℝ)+1)*(2*M)^(R+1)*(2*ε)) ≤ ‖Y*σ-σ*Y‖ := by
    have e : Y'*σ-σ*Y'=(Y*σ-σ*Y)-((Y-Y')*σ-σ*(Y-Y')) := by noncomm_ring
    have h1 := norm_sub_le (Y*σ-σ*Y) ((Y-Y')*σ-σ*(Y-Y'))
    rw [←e,hfront] at h1
    have h2 := commutator_norm_le (Y-Y') σ hσ1
    linarith only [h1,h2,hΔ]
  have hsplit : transported b t (probe s 0)*σ-σ*transported b t (probe s 0)=
      (t^(R+1)/((R+1).factorial:ℝ)) • (Y*σ-σ*Y)+(Rem*σ-σ*Rem) := by
    rw [←hpoly,hRem]
    noncomm_ring
  rw [hflow,hsplit]
  have h3 := norm_sub_norm_le ((t^(R+1)/((R+1).factorial:ℝ)) • (Y*σ-σ*Y)) (-(Rem*σ-σ*Rem))
  rw [sub_neg_eq_add,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity)] at h3
  have h4 := commutator_norm_le Rem σ hσ1
  have h5 := mul_le_mul_of_nonneg_left hmain
    (by positivity : (0:ℝ) ≤ t^(R+1)/((R+1).factorial:ℝ))
  linarith only [h3,h4,h5,hRemn]

end GoodSite

/-- The sites of a finite set, as an index type. -/
private abbrev Chosen (G : Finset (Fin (n+2))) := {s : Fin (n+2) // s ∈ G}

/-- **Few sites with a signal.** Let V be a unitary of spread R with
‖exp(-itH) - zV‖ ≤ ρ ≤ 2/5 for a phase z, and let G be sites at pairwise
distance at least 2p+3 where the terms of -H meeting the sites within p steps
have norm at most M and the probe evolved by them fails to commute with σ¹ at
distance R+1 by at least 2τ. If the truncation errors 2(2Mt)^p of that many
sites stay small, then (1-ρ²/2) · #G · τ ≤ 3π². -/
theorem spread_fit_site_count_of_signal (u : PathShell n) {R p : ℕ} {t ρ M τ : ℝ} (hRp : R ≤ p)
    (ht : 0 ≤ t) (hρ : ρ ≤ 2/5) (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' → s.val+(2*p+3) ≤ s'.val ∨ s'.val+(2*p+3) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+R+1 ≤ n+1)
    (hcore : ∀ s ∈ G, ‖coreHamiltonian (-u) s p‖ ≤ M)
    (hsig : ∀ s ∈ G, 2*τ ≤ ‖localProbe (-u) s 0 p t*probe (shift s (R+1)) 1-
      probe (shift s (R+1)) 1*localProbe (-u) s 0 p t‖)
    (hsmall : 2*(2*M*t)^p ≤ 1/5)
    (herr : 8*((G.card:ℝ)*(2*(2*M*t)^p))+
      2*((G.card:ℝ)*(2*(2*M*t)^p))*(2*(G.card:ℝ)+(G.card:ℝ)*(2*(2*M*t)^p)) ≤ 1)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ ≤ ρ) :
    (1-ρ^2/2)*((G.card:ℝ)*τ) ≤ 3*π^2 := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨s₀,hs₀⟩
  · rw [card_empty,Nat.cast_zero,zero_mul,mul_zero]
    positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hcore s₀ hs₀)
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
  -- windows
  have hdisj : ∀ i j : Chosen G, i ≠ j → Disjoint (ball (p+1) i.val) (ball (p+1) j.val) :=
    fun i j hij => by
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have h := hsep i.val i.2 j.val j.2 hne
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      simp only [ball,mem_filter,mem_univ,true_and] at hv hv'
      omega
  -- the reflections V σ V*
  have hc : ∀ j : Chosen G, (V*probe j.val 0*star V).IsHermitian := fun j =>
    Matrix.isHermitian_mul_mul_conjTranspose V (probe_isHermitian j.val 0)
  have hc2 : ∀ j : Chosen G, V*probe j.val 0*star V*(V*probe j.val 0*star V)=1 := fun j => by
    calc V*probe j.val 0*star V*(V*probe j.val 0*star V)
        =V*probe j.val 0*(star V*V)*probe j.val 0*star V := by simp only [mul_assoc]
      _ = V*(probe j.val 0*probe j.val 0)*star V := by
        rw [hVV,mul_one]
        simp only [mul_assoc]
      _ = 1 := by rw [probe_mul_self,mul_one,hVV']
  have hcS : ∀ j : Chosen G, IsSiteSupported (ball (p+1) j.val) (V*probe j.val 0*star V) :=
    fun j => IsSiteSupported.mono (fun v hv => by
      obtain ⟨s',hs',h1,h2⟩ := mem_thicken.mp hv
      rw [mem_singleton] at hs'
      subst hs'
      simp only [ball,mem_filter,mem_univ,true_and]
      omega) (hspread {j.val} (probe j.val 0) (probe_supported j.val 0))
  have hcS' : ∀ j : Chosen G, IsSiteSupported (ball (p+1) j.val) (localProbe (-u) j.val 0 p t) :=
    fun j => IsSiteSupported.mono (fun v hv => by
      have := probeWindow_range j.val p hv
      simp only [ball,mem_filter,mem_univ,true_and]
      omega) (localProbe_supported (-u) j.val 0 p t)
  -- truncation of the evolved probes
  have htr : ∀ j : Chosen G, ‖U*probe j.val 0*star U-localProbe (-u) j.val 0 p t‖ ≤ e₀ :=
    fun j => by
      have h := localProbe_error_of_norm (-u) j.val 0 p (hcore j.val j.2) ht
      rw [hneg,star_star] at h
      rw [he₀]
      exact h
  -- the two conjugations of one probe are 2ρ apart
  have hmoveU : ∀ j : Chosen G, ‖U*probe j.val 0*star U-V*probe j.val 0*star V‖ ≤ 2*ρ :=
    fun j => by
      have hσn : ‖probe j.val 0‖=1 := norm_probe _ _
      have e2 : (z • V)*probe j.val 0*star (z • V)=V*probe j.val 0*star V := by
        rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
      have e : U*probe j.val 0*star U-V*probe j.val 0*star V=
          (U-z • V)*probe j.val 0*star U+(z • V)*probe j.val 0*star (U-z • V) := by
        rw [←e2,star_sub]
        noncomm_ring
      have h1 : ‖(U-z • V)*probe j.val 0*star U‖ ≤ ρ := by
        have h := (norm_mul_le ((U-z • V)*probe j.val 0) (star U)).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        rw [hUn,hσn,mul_one,mul_one] at h
        exact h.trans hfit
      have h2 : ‖(z • V)*probe j.val 0*star (U-z • V)‖ ≤ ρ := by
        have h := (norm_mul_le ((z • V)*probe j.val 0) (star (U-z • V))).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        rw [hWn,hσn,mul_one,one_mul,norm_star] at h
        exact h.trans hfit
      rw [e]
      exact (norm_add_le _ _).trans (by linarith only [h1,h2])
  have hd : ∀ j : Chosen G, ‖localProbe (-u) j.val 0 p t-V*probe j.val 0*star V‖ ≤ 1 :=
    fun j => by
      have h := norm_sub_le_norm_sub_add_norm_sub (localProbe (-u) j.val 0 p t)
        (U*probe j.val 0*star U) (V*probe j.val 0*star V)
      rw [norm_sub_rev (localProbe (-u) j.val 0 p t) (U*probe j.val 0*star U)] at h
      linarith only [h,htr j,hmoveU j,hρ,hsmall]
  -- the sum of the probes and the unitary carrying V σ V* to U σ U*
  obtain ⟨B,hB⟩ : ∃ B : Reg (n+2), B=∑ j : Chosen G, probe j.val 0 := ⟨_,rfl⟩
  have hBh : B.IsHermitian := by
    rw [hB]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun j _ => probe_isHermitian j.val 0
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
  have hcard : (univ : Finset (Chosen G)).card=G.card := by
    rw [card_univ,Fintype.card_coe]
  have hX : ‖V*B*star V-∑ j : Chosen G, V*probe j.val 0*star V‖ ≤ (G.card:ℝ)*e₀ := by
    have e1 : V*B*star V-∑ j : Chosen G, V*probe j.val 0*star V=0 := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,sub_self]
    rw [e1,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) he₀0
  have hX' : ‖star z • (U*star V)*(V*B*star V)*star (star z • (U*star V))-
      ∑ j : Chosen G, localProbe (-u) j.val 0 p t‖ ≤ (G.card:ℝ)*e₀ := by
    have e1 : U*B*star U-∑ j : Chosen G, localProbe (-u) j.val 0 p t=
        ∑ j : Chosen G, (U*probe j.val 0*star U-localProbe (-u) j.val 0 p t) := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    rw [hconj,e1]
    calc ‖∑ j : Chosen G, (U*probe j.val 0*star U-localProbe (-u) j.val 0 p t)‖
        ≤ ∑ j : Chosen G, ‖U*probe j.val 0*star U-localProbe (-u) j.val 0 p t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Chosen G, e₀ := sum_le_sum fun j _ => htr j
      _ = (G.card:ℝ)*e₀ := by rw [sum_const,nsmul_eq_mul,hcard]
  have hcond : 8*((G.card:ℝ)*e₀)+2*((G.card:ℝ)*e₀)*
      (2*((univ : Finset (Chosen G)).card:ℝ)+(G.card:ℝ)*e₀) ≤ 1 := by
    rw [hcard]
    exact herr
  have hfold := reflection_fold_bound (fun j : Chosen G => ball (p+1) j.val) hdisj
    (fun j => V*probe j.val 0*star V) (fun j => localProbe (-u) j.val 0 p t) hc hc2
    (fun j => localProbe_isHermitian (-u) j.val 0 p t)
    (fun j => localProbe_mul_self (-u) j.val 0 p t) hcS hcS' hd univ ⟨V*B*star V,hXsa⟩ hP hX hX'
    hδ hdist hcond
  -- each good site moves by at least τ
  have hlow : ∀ j : Chosen G, τ ≤ ‖localProbe (-u) j.val 0 p t-V*probe j.val 0*star V‖ :=
    fun j => by
      have h1 := hsig j.val j.2
      have hcomm : Commute (V*probe j.val 0*star V) (probe (shift j.val (R+1)) 1) := by
        refine commute_of_isSiteSupported_disjoint ?_
          (hspread {j.val} (probe j.val 0) (probe_supported j.val 0)) (probe_supported _ _)
        refine Finset.disjoint_singleton_right.mpr fun hmem => ?_
        obtain ⟨s',hs',h2,h3⟩ := mem_thicken.mp hmem
        rw [mem_singleton] at hs'
        subst hs'
        have hend' := hend j.val j.2
        rw [shift_val (by omega)] at h2
        omega
      obtain ⟨σ,hσd⟩ : ∃ σ : Reg (n+2), σ=probe (shift j.val (R+1)) 1 := ⟨_,rfl⟩
      rw [←hσd] at h1 hcomm
      have hσ1 : ‖σ‖ ≤ 1 := by rw [hσd,norm_probe]
      obtain ⟨c',hc'⟩ : ∃ c' : Reg (n+2), c'=localProbe (-u) j.val 0 p t := ⟨_,rfl⟩
      obtain ⟨c,hcd⟩ : ∃ c : Reg (n+2), c=V*probe j.val 0*star V := ⟨_,rfl⟩
      rw [←hc'] at h1 ⊢
      rw [←hcd] at hcomm ⊢
      have e : c'*σ-σ*c'=(c'-c)*σ-σ*(c'-c) := by
        rw [sub_mul,mul_sub,hcomm.eq]
        abel
      rw [e] at h1
      have h2 := commutator_norm_le (c'-c) σ hσ1
      linarith only [h1,h2]
  have hsum : (G.card:ℝ)*τ ≤
      ∑ j : Chosen G, ‖localProbe (-u) j.val 0 p t-V*probe j.val 0*star V‖ := by
    calc (G.card:ℝ)*τ=∑ _j : Chosen G, τ := by rw [sum_const,nsmul_eq_mul,hcard]
      _ ≤ _ := sum_le_sum fun j _ => hlow j
  exact (mul_le_mul_of_nonneg_left hsum hδ).trans hfold

/-- **Few good sites.** Let V be a unitary of spread R with
‖exp(-itH) - zV‖ ≤ ρ ≤ 2/5 for a phase z. The sites at pairwise distance at
least 2p+3 near which -H is within ε of the path of R+1 bonds number at most
3π²/((1-ρ²/2)τ), τ the signal of one site past distance R, as long as the
truncation errors 2(2Mt)^p, M = R+1+ε, of that many sites stay small. -/
theorem spread_fit_site_count (u : PathShell n) {R p : ℕ} {t ρ ε : ℝ} (hRp : R ≤ p)
    (ht : 0 ≤ t) (hρ : ρ ≤ 2/5) (G : Finset (Fin (n+2)))
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' → s.val+(2*p+3) ≤ s'.val ∨ s'.val+(2*p+3) ≤ s.val)
    (hend : ∀ s ∈ G, s.val+R+1 ≤ n+1)
    (hgood : ∀ s ∈ G, ‖coreHamiltonian (-u) s p-pathChain (shift s) R‖ ≤ ε)
    (hsmall : 2*(2*((R:ℝ)+1+ε)*t)^p ≤ 1/5)
    (herr : 8*((G.card:ℝ)*(2*(2*((R:ℝ)+1+ε)*t)^p))+
      2*((G.card:ℝ)*(2*(2*((R:ℝ)+1+ε)*t)^p))*
        (2*(G.card:ℝ)+(G.card:ℝ)*(2*(2*((R:ℝ)+1+ε)*t)^p)) ≤ 1)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖ ≤ ρ) :
    (1-ρ^2/2)*((G.card:ℝ)*(t^(R+1)/((R+1).factorial:ℝ)*
      (2^(R+1)-2*((R:ℝ)+1)*(2*((R:ℝ)+1+ε))^(R+1)*ε)-
        (2*((R:ℝ)+1+ε)*t)^(R+2)/((R+2).factorial:ℝ))) ≤ 3*π^2 := by
  obtain ⟨M,hMd⟩ : ∃ M : ℝ, M=(R:ℝ)+1+ε := ⟨_,rfl⟩
  rw [←hMd] at hsmall herr ⊢
  refine spread_fit_site_count_of_signal u (M := M) hRp ht hρ G hsep hend (fun s hs => ?_)
    (fun s hs => ?_) hsmall herr hV hspread hz hfit
  · have h := norm_add_le (pathChain (shift s) R) (coreHamiltonian (-u) s p-pathChain (shift s) R)
    rw [add_sub_cancel] at h
    linarith only [h,hgood s hs,norm_pathChain_le (x := shift s) (R := R),hMd]
  · have h1 := localProbe_commutator_ge (-u) s p R hRp (hend s hs) ht (hgood s hs)
    rw [←hMd] at h1
    exact le_trans (le_of_eq (by ring)) h1

#print axioms localProbe_commutator_ge
#print axioms spread_fit_site_count_of_signal
#print axioms spread_fit_site_count
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
