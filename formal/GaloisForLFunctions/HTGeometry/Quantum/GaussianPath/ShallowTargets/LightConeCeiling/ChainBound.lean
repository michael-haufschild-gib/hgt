import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.CommutatorBound
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.WindowTail
import GaloisForLFunctions.HTGeometry.SiteSupportedEvolutionFactorization

/-!
# Lieb–Robinson bound for the Pauli chain

Cut the chain after the sites c, c+1, …, c+R. Operators on the sites up to
c+k form the level k: the terms behind the cut keep it (their evolution acts
on the same sites), the nine terms across it carry it one site further, and
the terms beyond it commute with it. For z acting on the sites up to c and q
acting beyond c+R, at every time t,

  ‖[U_t^* z U_t, q]‖ ≤ 2 ‖z‖ ‖q‖ ∏_{k ≤ R} 2‖h_{c+k}‖ · |t|^(R+1)/(R+1)!,

h_e the part of H across the cut after the site e. The product runs over
the local bonds only; a bond with vanishing couplings stops the light cone.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  Dephasing.GappedSpin.CentralCut
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private skew_of_selfAdjoint from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
open private bracket_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.WindowTail
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegChainBound (N : ℕ) : CStarAlgebra (Reg N) where

variable {n : ℕ}

theorem pathHamiltonian_neg (v : PathShell n) : pathHamiltonian (-v)=-pathHamiltonian v := by
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [PiLp.neg_apply,Complex.ofReal_neg,neg_smul]

/-- A restricted chain is bounded by the number of its terms times the
largest of their couplings. -/
theorem norm_restricted_le (P : PathLabel n → Prop) [DecidablePred P] (v : PathShell n) {M : ℝ}
    (h : ∀ l, P l → |v l| ≤ M) :
    ‖pathHamiltonian (restricted P v)‖ ≤ ((univ.filter P).card:ℝ)*M := by
  classical
  calc ‖pathHamiltonian (restricted P v)‖ ≤ ∑ l : PathLabel n, |restricted P v l| := by
        rw [pathHamiltonian_eq_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
        rw [norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ l : PathLabel n, (if P l then M else 0) := sum_le_sum fun l _ => by
        by_cases hl : P l
        · rw [if_pos hl,restricted_eq _ hl]
          exact h l hl
        · rw [if_neg hl,restricted_zero _ hl,abs_zero]
    _ = ((univ.filter P).card:ℝ)*M := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]

/-- The terms across a cut have norm at most nine times the largest coupling. -/
theorem across_norm_le (v : PathShell n) (c : ℕ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ l, |v l| ≤ M) :
    ‖pathHamiltonian (restricted (Across c) v)‖ ≤ 9*M := by
  classical
  exact (norm_restricted_le _ v fun l _ => h l).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast across_card c) hM)

/-- **The cuts after c form a light cone** for every detector beyond c+R. -/
theorem chain_isLightCone (v : PathShell n) (c R : ℕ) {q : Reg (n+2)}
    (hq : IsSiteSupported (sitesUpTo (c+R))ᶜ q) :
    IsLightCone R ((-Complex.I) • pathHamiltonian v)
      (fun k => (-Complex.I) • pathHamiltonian (restricted (Behind (c+k)) v))
      (fun k => (-Complex.I) • pathHamiltonian (restricted (Across (c+k)) v))
      (fun (k : ℕ) (y : Reg (n+2)) => IsSiteSupported (sitesUpTo (c+k)) y) q where
  skew k _ := skew_of_selfAdjoint (isSelfAdjoint_pathHamiltonian _)
  keep k _ s y hy := by
    have hH := behind_supported v (c+k)
    change IsSiteSupported (sitesUpTo (c+k))
      (transported ((-Complex.I) • pathHamiltonian (restricted (Behind (c+k)) v)) s y)
    rw [transported_probe _ y (isSelfAdjoint_pathHamiltonian _) s]
    have hU := isSiteSupported_unitaryEvolution hH s
    have hU' : IsSiteSupported (sitesUpTo (c+k))
        (star (unitaryEvolution (pathHamiltonian (restricted (Behind (c+k)) v)) s)) := by
      rw [Matrix.star_eq_conjTranspose]
      exact hU.conjTranspose
    exact (hU'.matrix_mul hy).matrix_mul hU
  step k _ y hy := by
    change IsSiteSupported (sitesUpTo (c+k+1))
      (bracketStep ((-Complex.I) • pathHamiltonian (restricted (Across (c+k)) v)) y)
    exact bracket_supported ((across_supported v (c+k)).complex_smul (-Complex.I))
      (hy.mono (sitesUpTo_mono (Nat.le_succ _)))
  far k _ y hy := by
    change bracketStep ((-Complex.I) • pathHamiltonian v-
      (-Complex.I) • pathHamiltonian (restricted (Behind (c+k)) v)-
        (-Complex.I) • pathHamiltonian (restricted (Across (c+k)) v)) y=0
    have e : (-Complex.I) • pathHamiltonian v-
        (-Complex.I) • pathHamiltonian (restricted (Behind (c+k)) v)-
        (-Complex.I) • pathHamiltonian (restricted (Across (c+k)) v)=
          (-Complex.I) • pathHamiltonian (restricted (Ahead (c+k)) v) := by
      rw [cut_split v (c+k),smul_add,smul_add]
      abel
    rw [e]
    exact sub_eq_zero.mpr (commute_of_isSiteSupported_disjoint disjoint_compl_right hy
      ((ahead_supported v (c+k)).complex_smul (-Complex.I))).eq
  blind k hk y hy := by
    have hd : Disjoint (sitesUpTo (n := n) (c+k)) (sitesUpTo (c+R))ᶜ :=
      disjoint_compl_right.mono_left (sitesUpTo_mono (by omega))
    exact (commute_of_isSiteSupported_disjoint hd hy hq).eq

/-- **Lieb–Robinson bound for the chain**, forward in time. -/
theorem chain_commutator_le (v : PathShell n) (c R : ℕ) {z q : Reg (n+2)}
    (hz : IsSiteSupported (sitesUpTo c) z) (hq : IsSiteSupported (sitesUpTo (c+R))ᶜ q)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖star (unitaryEvolution (pathHamiltonian v) t)*z*unitaryEvolution (pathHamiltonian v) t*q-
      q*(star (unitaryEvolution (pathHamiltonian v) t)*z*unitaryEvolution (pathHamiltonian v) t)‖ ≤
        2*‖z‖*‖q‖*((∏ k ∈ range (R+1), 2*‖pathHamiltonian (restricted (Across (c+k)) v)‖)*
          (t^(R+1)/((R+1).factorial:ℝ))) := by
  have h := (chain_isLightCone v c R hq).commutator_bound
    (skew_of_selfAdjoint (isSelfAdjoint_pathHamiltonian v))
    (β := fun k => ‖pathHamiltonian (restricted (Across (c+k)) v)‖)
    (fun k _ => le_of_eq (by rw [norm_smul,norm_neg,Complex.norm_I,one_mul])) (z := z) hz ht
  rwa [transported_probe _ z (isSelfAdjoint_pathHamiltonian v) t] at h

/-- **Lieb–Robinson bound for the chain**, at every time. -/
theorem chain_commutator_le_abs (v : PathShell n) (c R : ℕ) {z q : Reg (n+2)}
    (hz : IsSiteSupported (sitesUpTo c) z) (hq : IsSiteSupported (sitesUpTo (c+R))ᶜ q) (t : ℝ) :
    ‖star (unitaryEvolution (pathHamiltonian v) t)*z*unitaryEvolution (pathHamiltonian v) t*q-
      q*(star (unitaryEvolution (pathHamiltonian v) t)*z*unitaryEvolution (pathHamiltonian v) t)‖ ≤
        2*‖z‖*‖q‖*((∏ k ∈ range (R+1), 2*‖pathHamiltonian (restricted (Across (c+k)) v)‖)*
          (|t|^(R+1)/((R+1).factorial:ℝ))) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact chain_commutator_le v c R hz hq ht
  · have h := chain_commutator_le (-v) c R hz hq (neg_nonneg.mpr ht)
    have e : unitaryEvolution (pathHamiltonian (-v)) (-t)=unitaryEvolution (pathHamiltonian v) t := by
      rw [pathHamiltonian_neg]
      unfold unitaryEvolution
      rw [smul_neg,neg_smul,smul_neg,neg_neg]
    have hr (k : ℕ) : restricted (Across (c+k)) (-v)=-restricted (Across (c+k)) v := by
      ext l
      by_cases hl : Across (c+k) l
      · rw [PiLp.neg_apply,restricted_eq _ hl,restricted_eq _ hl,PiLp.neg_apply]
      · rw [PiLp.neg_apply,restricted_zero _ hl,restricted_zero _ hl,neg_zero]
    rw [e] at h
    simp only [hr,pathHamiltonian_neg,norm_neg] at h
    rwa [abs_of_nonpos ht]

#print axioms chain_commutator_le_abs
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
