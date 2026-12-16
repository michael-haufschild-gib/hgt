import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.BlockFit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.EnergyRotation.Splitting
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.DeterminantalCircuitBarriers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.EnergyRotation.LocalCommutator

/-!
# Fits of spread 0, 1, 2, 3 by one, two and three layers

Split the chain H into its fields F and its bonds, and into the terms P inside
the pairs {2i, 2i+1} (the fields and the bonds from even sites) and the bonds C
from odd sites. Then e^{-itF} has spread 0, e^{-itP} and e^{-itC} have spread 1,
and with U_t = e^{-itH}:

  ‖U_t - e^{-itF}‖ ≤ t Σ|u|,
  ‖e^{-itP} e^{-itC} - U_t‖ ≤ 42 t² Σ u²,
  ‖e^{-itP/2} e^{-itC} e^{-itP/2} - U_t‖ ≤ 4 t³ Σ_s m_s³ ≤ 264600 t³ Σ|u|³,

where m_s is the total coupling of the terms meeting the sites within two steps
of s: the double commutators [P,[P,C]] and [C,[C,P]] are sums of local pieces,
one for each first site of a term. For Gaussian couplings the three sums are
extensive, so fits of spread 1, 2, 3 exist while K t, K t², K t³ are small.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites LocalPatches Dephasing.GappedSpin.CentralCut
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private restricted_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegLayers (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

section Layers

/-- The fields of the chain. -/
def fieldTerms (u : PathShell n) : PathShell n := restricted (fun l => labelLo l=labelHi l) u

/-- The bonds of the chain. -/
def bondTerms (u : PathShell n) : PathShell n := restricted (fun l => ¬labelLo l=labelHi l) u

/-- The terms inside the pairs {2i, 2i+1}: the fields and the bonds from even sites. -/
def pairTerms (u : PathShell n) : PathShell n := restricted (fun l => labelLo l/2=labelHi l/2) u

/-- The bonds from odd sites, joining consecutive pairs. -/
def crossTerms (u : PathShell n) : PathShell n :=
  restricted (fun l => ¬labelLo l/2=labelHi l/2) u

private theorem split_restricted (u : PathShell n) (P : PathLabel n → Prop) :
    pathHamiltonian u=
      pathHamiltonian (restricted P u)+pathHamiltonian (restricted (fun l => ¬P l) u) := by
  conv_lhs => rw [←restricted_true u]
  exact restricted_add u (fun l => ⟨fun _ => em (P l),fun _ => trivial⟩) (fun _ h1 h2 => h2 h1)

theorem field_bond_split (u : PathShell n) :
    pathHamiltonian u=pathHamiltonian (fieldTerms u)+pathHamiltonian (bondTerms u) :=
  split_restricted u _

theorem pair_cross_split (u : PathShell n) :
    pathHamiltonian u=pathHamiltonian (pairTerms u)+pathHamiltonian (crossTerms u) :=
  split_restricted u _

/-- The fields evolve each site separately. -/
theorem fieldTerms_spread (u : PathShell n) (t : ℝ) :
    HasSpread 0 (unitaryEvolution (pathHamiltonian (fieldTerms u)) t) :=
  decoupled_spread _ (fun j => j) 0 (fun i j h => by
      have h' : i.val=j.val := h
      omega)
    (fun l hl => by
      show labelLo l=labelHi l
      by_contra h
      exact hl (restricted_zero (P := fun l => labelLo l=labelHi l) u h)) t

/-- The terms inside the pairs evolve each pair separately. -/
theorem pairTerms_spread (u : PathShell n) (t : ℝ) :
    HasSpread 1 (unitaryEvolution (pathHamiltonian (pairTerms u)) t) :=
  decoupled_spread _ (fun j => j/2) 1 (fun i j h => by
      have h' : i.val/2=j.val/2 := h
      omega)
    (fun l hl => by
      show labelLo l/2=labelHi l/2
      by_contra h
      exact hl (restricted_zero (P := fun l => labelLo l/2=labelHi l/2) u h)) t

/-- The bonds from odd sites evolve each pair {2i-1, 2i} separately. -/
theorem crossTerms_spread (u : PathShell n) (t : ℝ) :
    HasSpread 1 (unitaryEvolution (pathHamiltonian (crossTerms u)) t) :=
  decoupled_spread _ (fun j => (j+1)/2) 1 (fun i j h => by
      have h' : (i.val+1)/2=(j.val+1)/2 := h
      omega)
    (fun l hl => by
      show (labelLo l+1)/2=(labelHi l+1)/2
      by_contra h
      have h1 := labelLo_le_hi l
      have h2 := labelHi_le l
      exact hl (restricted_zero (P := fun l => ¬labelLo l/2=labelHi l/2) u
        (fun hP => hP (by omega)))) t

end Layers

section Errors

/-- The norm of a chain is at most the ℓ¹ norm of its couplings. -/
theorem norm_pathHamiltonian_le_l1 (v : PathShell n) : ‖pathHamiltonian v‖ ≤ ∑ l, |v l| := by
  rw [pathHamiltonian_eq_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem norm_sq_restricted_le (P : PathLabel n → Prop) (u : PathShell n) :
    ‖restricted P u‖^2 ≤ ‖u‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun l _ => ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_restricted_le P u l) 2

private theorem skew {H : Reg (n+2)} (hH : IsSelfAdjoint H) :
    (-Complex.I) • H ∈ skewAdjoint (Reg (n+2)) := by
  change star ((-Complex.I) • H)= -((-Complex.I) • H)
  rw [star_smul,hH.star_eq,star_neg,Complex.star_def,Complex.conj_I,neg_neg,neg_smul,neg_neg]

private theorem comm_smul (c : ℂ) (X Y : Reg (n+2)) :
    (c • X)*(c • Y)-(c • Y)*(c • X)=(c*c) • (X*Y-Y*X) := by
  rw [smul_mul_smul_comm,smul_mul_smul_comm,smul_sub]

private theorem dcomm_smul (c : ℂ) (X Y : Reg (n+2)) :
    (c • X)*((c • X)*(c • Y)-(c • Y)*(c • X))-((c • X)*(c • Y)-(c • Y)*(c • X))*(c • X)=
      (c*(c*c)) • (X*(X*Y-Y*X)-(X*Y-Y*X)*X) := by
  rw [comm_smul,smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (c*c) c,smul_sub]

/-- **One layer of fields.** -/
theorem field_layer_error (u : PathShell n) {t : ℝ} (ht : 0 ≤ t) :
    ‖unitaryEvolution (pathHamiltonian u) t-unitaryEvolution (pathHamiltonian (fieldTerms u)) t‖ ≤
      t*∑ l, |u l| := by
  have h := norm_unitaryEvolution_sub_le (pathHamiltonian u) (pathHamiltonian (fieldTerms u))
    (isSelfAdjoint_pathHamiltonian u) (isSelfAdjoint_pathHamiltonian _) t
  have e : pathHamiltonian u-pathHamiltonian (fieldTerms u)=pathHamiltonian (bondTerms u) := by
    rw [field_bond_split u,add_sub_cancel_left]
  rw [e,abs_of_nonneg ht] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((norm_pathHamiltonian_le_l1 _).trans
    (sum_le_sum fun l _ => abs_restricted_le _ u l)) ht)

/-- **Two layers (Lie–Trotter).** -/
theorem lie_layer_error (u : PathShell n) {t : ℝ} (ht : 0 ≤ t) :
    ‖unitaryEvolution (pathHamiltonian (pairTerms u)) t*
        unitaryEvolution (pathHamiltonian (crossTerms u)) t-
      unitaryEvolution (pathHamiltonian u) t‖ ≤ 42*t^2*‖u‖^2 := by
  have h := EnergyRotation.split_error ((-Complex.I) • pathHamiltonian (pairTerms u))
    ((-Complex.I) • pathHamiltonian (crossTerms u)) (skew (isSelfAdjoint_pathHamiltonian _))
    (skew (isSelfAdjoint_pathHamiltonian _)) t ht
  rw [←smul_add,←pair_cross_split u,comm_smul,norm_smul] at h
  have hI : ‖-Complex.I*-Complex.I‖=1 := by simp
  rw [hI,one_mul] at h
  have hc := EnergyRotation.path_pair_commutator (pairTerms u) (crossTerms u)
  have hp : ‖pairTerms u‖^2 ≤ ‖u‖^2 := norm_sq_restricted_le _ u
  have hq : ‖crossTerms u‖^2 ≤ ‖u‖^2 := norm_sq_restricted_le _ u
  have ht2 : 0 ≤ t^2/2 := by positivity
  calc _ ≤ t^2/2*‖pathHamiltonian (pairTerms u)*pathHamiltonian (crossTerms u)-
        pathHamiltonian (crossTerms u)*pathHamiltonian (pairTerms u)‖ := h
    _ ≤ t^2/2*(42*(‖u‖^2+‖u‖^2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (by linarith only [hp,hq])) ht2
    _ = 42*t^2*‖u‖^2 := by ring

/-- **Three layers (Strang).** -/
theorem strang_layer_error (u : PathShell n) {t : ℝ} (ht : 0 ≤ t) :
    ‖unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)*
        unitaryEvolution (pathHamiltonian (crossTerms u)) t*
          unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)-
      unitaryEvolution (pathHamiltonian u) t‖ ≤
      1/2*(‖pathHamiltonian (pairTerms u)*(pathHamiltonian (pairTerms u)*
            pathHamiltonian (crossTerms u)-pathHamiltonian (crossTerms u)*
              pathHamiltonian (pairTerms u))-(pathHamiltonian (pairTerms u)*
            pathHamiltonian (crossTerms u)-pathHamiltonian (crossTerms u)*
              pathHamiltonian (pairTerms u))*pathHamiltonian (pairTerms u)‖+
        ‖pathHamiltonian (crossTerms u)*(pathHamiltonian (crossTerms u)*
            pathHamiltonian (pairTerms u)-pathHamiltonian (pairTerms u)*
              pathHamiltonian (crossTerms u))-(pathHamiltonian (crossTerms u)*
            pathHamiltonian (pairTerms u)-pathHamiltonian (pairTerms u)*
              pathHamiltonian (crossTerms u))*pathHamiltonian (crossTerms u)‖)*t^3 := by
  have h := AccuracyScales.TenthPlateau.norm_strang_doubleCommutator_le
    ((-Complex.I) • pathHamiltonian (pairTerms u)) ((-Complex.I) • pathHamiltonian (crossTerms u))
    (skew (isSelfAdjoint_pathHamiltonian _)) (skew (isSelfAdjoint_pathHamiltonian _)) t ht
  rw [←smul_add,←pair_cross_split u,dcomm_smul,dcomm_smul,norm_smul,norm_smul] at h
  have hI : ‖-Complex.I*(-Complex.I*-Complex.I)‖=1 := by simp
  rwa [hI,one_mul,one_mul] at h

end Errors

section DoubleCommutators

/-- Total coupling of the terms meeting the sites within two steps of s. -/
def nearMass (u : PathShell n) (s : Fin (n+2)) : ℝ :=
  ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|

theorem nearMass_nonneg (u : PathShell n) (s : Fin (n+2)) : 0 ≤ nearMass u s :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Against an operator supported near s, a chain acts through its core at s. -/
private theorem comm_core (v : PathShell n) (s : Fin (n+2)) (p : ℕ) {X : Reg (n+2)}
    (hX : IsSiteSupported (probeCore s p) X) :
    pathHamiltonian v*X-X*pathHamiltonian v=coreHamiltonian v s p*X-X*coreHamiltonian v s p := by
  have hc : Commute (pathHamiltonianOnSites (probeCore s p)ᶜ v) X :=
    commute_of_isSiteSupported_disjoint disjoint_compl_left
      (pathHamiltonianOnSites_isSiteSupported _ v) hX
  unfold coreHamiltonian
  rw [sub_mul,mul_sub,hc.eq]
  abel

/-- The commutator of a chain with an operator supported on the core of s
radius p is at most twice the couplings meeting that core times the operator,
and it is supported one step further out. -/
private theorem comm_local (v : PathShell n) (s : Fin (n+2)) (p : ℕ) {X : Reg (n+2)}
    (hX : IsSiteSupported (probeCore s p) X) :
    ‖pathHamiltonian v*X-X*pathHamiltonian v‖ ≤
        2*(∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |v l|)*‖X‖ ∧
      IsSiteSupported (probeCore s (p+1)) (pathHamiltonian v*X-X*pathHamiltonian v) := by
  rw [comm_core v s p hX]
  refine ⟨?_,?_⟩
  · have h := (norm_sub_le (coreHamiltonian v s p*X) (X*coreHamiltonian v s p)).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hc := mul_le_mul_of_nonneg_right (norm_coreHamiltonian_le v s p) (norm_nonneg X)
    linarith only [h,hc,mul_comm ‖X‖ ‖coreHamiltonian v s p‖]
  · have hC : IsSiteSupported (probeCore s (p+1)) (coreHamiltonian v s p) := by
      have h := coreHamiltonian_supported v s p
      have e : probeWindow s p=probeCore s (p+1) :=
        (Function.iterate_succ_apply' incidentSites p {s}).symm
      rwa [e] at h
    have hX' := hX.mono (probeCore_mono s (Nat.le_succ p))
    rw [sub_eq_add_neg]
    exact (hC.matrix_mul hX').add (hX'.matrix_mul hC).neg

/-- The double commutator of a chain a with an operator supported on the core
of s of radius 1 is at most 4 m_s² times the operator, when |a| ≤ |u|. -/
private theorem double_comm_local (u a : PathShell n) (ha : ∀ l, |a l| ≤ |u l|) (s : Fin (n+2))
    {X : Reg (n+2)} (hX : IsSiteSupported (probeCore s 1) X) :
    ‖pathHamiltonian a*(pathHamiltonian a*X-X*pathHamiltonian a)-
        (pathHamiltonian a*X-X*pathHamiltonian a)*pathHamiltonian a‖ ≤
      4*nearMass u s^2*‖X‖ := by
  obtain ⟨h1,hs1⟩ := comm_local a s 1 hX
  obtain ⟨h2,_⟩ := comm_local a s 2 hs1
  have hm1 : ∑ l ∈ (probeCore s 1).biUnion pathIncidentLabels, |a l| ≤ nearMass u s :=
    (sum_le_sum_of_subset_of_nonneg
      (biUnion_subset_biUnion_of_subset_left _ (probeCore_mono s (by norm_num)))
      (fun _ _ _ => abs_nonneg _)).trans (sum_le_sum fun l _ => ha l)
  have hm2 : ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |a l| ≤ nearMass u s :=
    sum_le_sum fun l _ => ha l
  have hN := nearMass_nonneg u s
  have hY : ‖pathHamiltonian a*X-X*pathHamiltonian a‖ ≤ 2*nearMass u s*‖X‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hm1]) (norm_nonneg X))
  have k1 := mul_le_mul_of_nonneg_right (show 2*(∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels,
    |a l|) ≤ 2*nearMass u s by linarith only [hm2]) (norm_nonneg (pathHamiltonian a*X-X*pathHamiltonian a))
  have k2 := mul_le_mul_of_nonneg_left hY (by linarith only [hN] : (0:ℝ) ≤ 2*nearMass u s)
  have e : 2*nearMass u s*(2*nearMass u s*‖X‖)=4*nearMass u s^2*‖X‖ := by ring
  linarith only [h2,k1,k2,e]

/-- **Double commutators are local.** For chains a, b with |a|, |b| ≤ |u|,
‖[H(a),[H(a),H(b)]]‖ ≤ 4 Σ_s m_s³: split H(b) by the first site of its terms. -/
theorem norm_double_comm_le (u a b : PathShell n) (ha : ∀ l, |a l| ≤ |u l|)
    (hb : ∀ l, |b l| ≤ |u l|) :
    ‖pathHamiltonian a*(pathHamiltonian a*pathHamiltonian b-pathHamiltonian b*pathHamiltonian a)-
        (pathHamiltonian a*pathHamiltonian b-pathHamiltonian b*pathHamiltonian a)*
          pathHamiltonian a‖ ≤ 4*∑ s, nearMass u s^3 := by
  classical
  obtain ⟨A,hA⟩ : ∃ A : Reg (n+2), A=pathHamiltonian a := ⟨_,rfl⟩
  rw [←hA]
  have hsum : pathHamiltonian b=
      ∑ s : Fin (n+2), pathHamiltonian (restricted (fun l => labelLo l=s.val) b) := by
    conv_lhs => rw [←restricted_true b]
    exact restricted_sum univ b (P := fun _ => True)
      (Q := fun (s : Fin (n+2)) l => labelLo l=s.val)
      (fun l _ => ⟨⟨labelLo l,by
        have := labelLo_le_hi l
        have := labelHi_lt l
        omega⟩,mem_univ _,rfl⟩)
      (fun l i _ j _ hi hj => Fin.ext (hi.symm.trans hj)) (fun _ _ _ _ => trivial)
  let F : Reg (n+2) →+ Reg (n+2) :=
    AddMonoidHom.mk' (fun X => A*(A*X-X*A)-(A*X-X*A)*A) (fun X Y => by noncomm_ring)
  have hF : A*(A*pathHamiltonian b-pathHamiltonian b*A)-(A*pathHamiltonian b-pathHamiltonian b*A)*A=
      ∑ s : Fin (n+2), F (pathHamiltonian (restricted (fun l => labelLo l=s.val) b)) := by
    rw [←map_sum F,←hsum]
    rfl
  rw [hF,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  obtain ⟨X,hXd⟩ : ∃ X : Reg (n+2), X=pathHamiltonian (restricted (fun l => labelLo l=s.val) b) :=
    ⟨_,rfl⟩
  -- the terms with first site s act on s and s+1
  have hXs : IsSiteSupported (probeCore s 1) X := by
    rw [hXd]
    exact restricted_supported _ _ b fun l hl i hi => pathWord_none l i (by
      by_contra hc
      push Not at hc
      apply hi
      have h1 := labelHi_le l
      have hl' : labelLo l=s.val := hl
      rcases Nat.eq_or_lt_of_le hc.1 with h | h
      · have e : i=s := Fin.ext (by omega)
        rw [e]
        exact self_mem_probeCore s 1
      · have hi1 := i.isLt
        have e : i=shift s 1 := Fin.ext (by
          rw [shift_val (by omega)]
          omega)
        rw [e]
        exact shift_mem_probeCore s 1 (by omega))
  -- and their couplings are part of m_s
  have hXn : ‖X‖ ≤ nearMass u s := by
    rw [hXd]
    refine (norm_pathHamiltonian_le_l1 _).trans ?_
    rw [←sum_subset (subset_univ ((probeCore s 2).biUnion pathIncidentLabels)) (fun l _ hl => ?_)]
    · exact sum_le_sum fun l _ => (abs_restricted_le _ b l).trans (hb l)
    · have hnot : ¬labelLo l=s.val := fun hlo => hl (by
        refine mem_biUnion.mpr ⟨s,self_mem_probeCore s 2,?_⟩
        unfold pathIncidentLabels
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases l with ⟨w,α⟩ | ⟨e,ab⟩
        · show w=s
          exact Fin.ext hlo
        · show e.castSucc=s ∨ e.succ=s
          exact Or.inl (Fin.ext hlo))
      rw [restricted_zero _ hnot,abs_zero]
  rw [←hXd]
  have h := double_comm_local u a ha s hXs
  rw [←hA] at h
  have e : F X=A*(A*X-X*A)-(A*X-X*A)*A := rfl
  rw [e]
  calc _ ≤ 4*nearMass u s^2*‖X‖ := h
    _ ≤ 4*nearMass u s^2*nearMass u s := mul_le_mul_of_nonneg_left hXn (by positivity)
    _ = 4*nearMass u s^3 := by ring

/-- **Local masses are extensive in the cubes of the couplings.** Each window
holds at most 105 terms and each term lies in at most 6 windows. -/
theorem sum_nearMass_cube_le (u : PathShell n) :
    ∑ s, nearMass u s^3 ≤ 66150*∑ l, |u l|^3 := by
  classical
  have h1 (s : Fin (n+2)) : nearMass u s^3 ≤
      11025*∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 := by
    have hc : (((probeCore s 2).biUnion pathIncidentLabels).card:ℝ) ≤ 105 := by
      have h := (pathIncident_union_card (probeCore s 2)).trans
        (Nat.mul_le_mul_left 21 (probeCore_card s 2))
      exact_mod_cast h.trans (by norm_num)
    have h := pow_sum_le_card_mul_sum_pow (s := (probeCore s 2).biUnion pathIncidentLabels)
      (f := fun l => |u l|) (fun _ _ => abs_nonneg _) 2
    have hc2 : (((probeCore s 2).biUnion pathIncidentLabels).card:ℝ)^2 ≤ 11025 := by
      have h0 : (0:ℝ) ≤ ((probeCore s 2).biUnion pathIncidentLabels).card := Nat.cast_nonneg _
      nlinarith only [hc,h0]
    have hS : 0 ≤ ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 :=
      sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3
    exact h.trans (mul_le_mul_of_nonneg_right hc2 hS)
  have h2 : ∑ s : Fin (n+2), ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 ≤
      6*∑ l, |u l|^3 := by
    have e (s : Fin (n+2)) : ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 =
        ∑ l, if l ∈ (probeCore s 2).biUnion pathIncidentLabels then |u l|^3 else 0 :=
      by rw [sum_ite_mem,univ_inter]
    rw [sum_congr rfl fun s _ => e s,sum_comm,mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) 3)
    have hsub : (univ.filter fun s : Fin (n+2) => l ∈ (probeCore s 2).biUnion pathIncidentLabels) ⊆
        univ.filter fun s : Fin (n+2) => labelLo l ≤ s.val+2 ∧ s.val ≤ labelLo l+3 := fun s hs => by
      rw [mem_filter] at hs ⊢
      refine ⟨mem_univ _,?_⟩
      obtain ⟨v,hv,hlv⟩ := mem_biUnion.mp hs.2
      have hr := probeCore_range s 2 hv
      have hinc : pathIncident v l := by
        unfold pathIncidentLabels at hlv
        exact (mem_filter.mp hlv).2
      have hw := pathWord_ne_none_of_incident hinc
      have hlo : labelLo l ≤ v.val ∧ v.val ≤ labelHi l := by
        by_contra hc
        rw [not_and_or,not_le,not_le] at hc
        exact hw (pathWord_none l v hc)
      have h2 := labelHi_le l
      omega
    have hc6 : (univ.filter fun s : Fin (n+2) => labelLo l ≤ s.val+2 ∧ s.val ≤ labelLo l+3).card ≤
        6 := by
      calc _ ≤ (Icc (labelLo l-2) (labelLo l+3)).card :=
            card_le_card_of_injOn Fin.val (fun s hs => by
              have hs' := (mem_filter.mp (Finset.mem_coe.mp hs)).2
              exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩))
              Fin.val_injective.injOn
        _ ≤ 6 := by
          rw [Nat.card_Icc]
          omega
    exact_mod_cast (card_le_card hsub).trans hc6
  calc ∑ s, nearMass u s^3
      ≤ ∑ s : Fin (n+2), 11025*∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 :=
        sum_le_sum fun s _ => h1 s
    _ = 11025*∑ s : Fin (n+2), ∑ l ∈ (probeCore s 2).biUnion pathIncidentLabels, |u l|^3 := by
        rw [mul_sum]
    _ ≤ 11025*(6*∑ l, |u l|^3) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 66150*∑ l, |u l|^3 := by ring

/-- **Strang error in the cubes of the couplings.** -/
theorem strang_layer_bound (u : PathShell n) {t : ℝ} (ht : 0 ≤ t) :
    ‖unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)*
        unitaryEvolution (pathHamiltonian (crossTerms u)) t*
          unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)-
      unitaryEvolution (pathHamiltonian u) t‖ ≤ 264600*t^3*∑ l, |u l|^3 := by
  have h := strang_layer_error u ht
  have hA := norm_double_comm_le u (pairTerms u) (crossTerms u) (fun l => abs_restricted_le _ u l)
    (fun l => abs_restricted_le _ u l)
  have hB := norm_double_comm_le u (crossTerms u) (pairTerms u) (fun l => abs_restricted_le _ u l)
    (fun l => abs_restricted_le _ u l)
  have hS := sum_nearMass_cube_le u
  have ht3 : 0 ≤ t^3 := pow_nonneg ht 3
  refine h.trans ?_
  have k1 := mul_le_mul_of_nonneg_right (add_le_add hA hB) ht3
  have k2 := mul_le_mul_of_nonneg_right hS ht3
  linarith only [k1,k2]

end DoubleCommutators

/-- A fit of spread 0 within 1/5 once the ℓ¹ mass times t is small. -/
theorem fit_field (u : PathShell n) {t B c : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hs : ∑ l, |u l| ≤ B*((n:ℝ)+2)) (hc : ((n:ℝ)+2)*t ≤ c) (hBc : B*c ≤ 1/5) :
    ‖unitaryEvolution (pathHamiltonian u) t-unitaryEvolution (pathHamiltonian (fieldTerms u)) t‖ ≤
      1/5 := by
  have h := field_layer_error u ht
  have k1 := mul_le_mul_of_nonneg_left hs ht
  have k2 := mul_le_mul_of_nonneg_left hc hB
  linarith only [h,k1,k2,hBc]

/-- A fit of spread 2 within 1/5 once the ℓ² mass times t² is small. -/
theorem fit_lie (u : PathShell n) {t B c : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hs : ‖u‖^2 ≤ B*((n:ℝ)+2)) (hc : ((n:ℝ)+2)*t^2 ≤ c) (hBc : 42*(B*c) ≤ 1/5) :
    ‖unitaryEvolution (pathHamiltonian u) t-unitaryEvolution (pathHamiltonian (pairTerms u)) t*
        unitaryEvolution (pathHamiltonian (crossTerms u)) t‖ ≤ 1/5 := by
  rw [norm_sub_rev]
  have h := lie_layer_error u ht
  have k1 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 42*t^2)
  have k2 := mul_le_mul_of_nonneg_left hc hB
  linarith only [h,k1,k2,hBc]

/-- A fit of spread 3 within 1/5 once the cubic mass times t³ is small. -/
theorem fit_strang (u : PathShell n) {t B c : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hs : ∑ l, |u l|^3 ≤ B*((n:ℝ)+2)) (hc : ((n:ℝ)+2)*t^3 ≤ c) (hBc : 264600*(B*c) ≤ 1/5) :
    ‖unitaryEvolution (pathHamiltonian u) t-unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)*
        unitaryEvolution (pathHamiltonian (crossTerms u)) t*
          unitaryEvolution (pathHamiltonian (pairTerms u)) (t/2)‖ ≤ 1/5 := by
  rw [norm_sub_rev]
  have h := strang_layer_bound u ht
  have k1 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 264600*t^3)
  have k2 := mul_le_mul_of_nonneg_left hc hB
  linarith only [h,k1,k2,hBc]

#print axioms strang_layer_bound
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
