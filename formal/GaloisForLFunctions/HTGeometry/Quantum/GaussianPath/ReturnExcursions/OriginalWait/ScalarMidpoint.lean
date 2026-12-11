import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignCount
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.TransverseReturns.FirstWait

/-! # The anchored sign of the original scalar return

The square root of a scalar circuit fit splits the absolute midpoint
eigenphases between two antipodal arcs. First passage constrains the
resulting sign both before and after twice the original crossing.
-/
open Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
open EmptyVisitFlux.Subdivisions PrecisionReturns
noncomputable section
open private compose_error from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.TransverseReturns.FirstWait

private theorem choose_root_sign {p w : ℂ} (hw : ‖w‖=1) (h : ‖p^2-w^2‖ ≤ 1/10) :
    ∃ b : Bool, ‖p-(if b then -w else w)‖ ≤ 1/19 := by
  have hp : ‖p-w‖*‖p+w‖ ≤ 1/10 := by rwa [←norm_mul,show (p-w)*(p+w)=p^2-w^2 by ring]
  have ht : 2 ≤ ‖p+w‖+‖p-w‖ := calc
    (2:ℝ) = ‖(2:ℂ)*w‖ := by simp [hw]
    _ = ‖(p+w)-(p-w)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le ..
  have small {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hsum : 2 ≤ a+b) (hprod : a*b ≤ 1/10) : a ≤ 1/19 := by
    have hb : 1 ≤ b := by linarith only [hab,hsum]
    have ha₁ := (le_mul_of_one_le_right ha hb).trans hprod
    have hb₁ : 19/10 ≤ b := by linarith only [hsum,ha₁]
    linarith only [(mul_le_mul_of_nonneg_left hb₁ ha).trans hprod]
  by_cases he : ‖p-w‖ ≤ ‖p+w‖
  · exact ⟨false,small (norm_nonneg _) he (by rwa [add_comm]) hp⟩
  · refine ⟨true,?_⟩
    change ‖p-(-w)‖ ≤ 1/19
    rw [sub_neg_eq_add]
    exact small (norm_nonneg _) (le_of_not_ge he) ht (by rwa [mul_comm])

private theorem half_phase_sq {I : Type*} (E : I → ℝ) (i : I) (t : ℝ) :
    (anchorPhase E i (t/2))^2=anchorPhase E i t := by
  rw [anchorPhase,anchorPhase,sq,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every scalar visit at absolute date t selects a single anchored sign
at t/2, to error 1/19. Uniqueness allows error 1/5. -/
theorem scalar_visit_sign {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (t : ℝ)
    (ht : HasProjectiveCircuitApproximation K (1/10) 0 (unitaryEvolution H.val t)) :
    let V := H.2.isHermitian.eigenvectorUnitary
    let U := unitaryEvolution H.val (t/2)
    ∃ x : Fin d → Bool, (∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19) ∧
      ∀ y : Fin d → Bool, ∀ w : ℂ, ‖w‖=1 → ‖U-w • anchoredSpectralBooleanReflection e V y‖ ≤ 1/5 → y=x := by
  classical
  intro V U
  obtain ⟨c,hc,C,hC,hfit⟩ := ht
  rw [zeroGateCircuit_eval C hC] at hfit
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
  have hwn : ‖w‖ = 1 := by
    have h := congrArg norm hw
    rw [norm_pow,hc] at h
    nlinarith only [h,norm_nonneg w]
  let f (l : Fin K → Bool) := anchorPhase H.2.isHermitian.eigenvalues l (t/2)
  have hsq (l : Fin K → Bool) : ‖(f l)^2-w^2‖ ≤ 1/10 := by
    dsimp only [f]
    rw [half_phase_sq,hw]
    exact (norm_anchorPhase_sub_le_unitaryEvolution_sub_scalar H.2.isHermitian l t c).trans hfit
  choose bit hbit using fun l => choose_root_sign hwn (hsq l)
  let a := e.symm 0
  let z := if bit a then -w else w
  let x (i : Fin d) : Bool := decide (bit (e.symm i.succ) ≠ bit a)
  have hz : ‖z‖=1 := by cases h : bit a <;> simp [z,h,hwn]
  have hvalue (j : Fin (d+1)) :
      z * anchoredBooleanPacket x j = if bit (e.symm j) then -w else w := by
    refine Fin.cases (motive:=fun l => z*anchoredBooleanPacket x l = if bit (e.symm l) then -w else w) ?_ (fun i => ?_) j
    · simp [anchoredBooleanPacket,z,a]
    · cases ha : bit a <;> cases hb : bit (e.symm i.succ) <;>
        simp [anchoredBooleanPacket,z,x,ha,hb]
  have hclose : ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19 := by
    have hU : U=V.val*diagonal f*star V.val := unitaryEvolution_spectral H.2.isHermitian (t/2)
    rw [hU,anchoredSpectralBooleanReflection]
    change ‖V.val*diagonal f*star V.val-z • (V.val*diagonal (anchoredBooleanPacket x ∘ e)*star V.val)‖ ≤ _
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul,← Matrix.sub_mul,
      ← Matrix.mul_sub,Matrix.diagonal_sub,l2_opNorm_unitary_conj_eq V.property,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/19)).mpr
    intro l
    change ‖f l-z*anchoredBooleanPacket x (e l)‖ ≤ _
    rw [hvalue,e.symm_apply_apply]
    exact hbit l
  exact ⟨x,⟨z,hz,hclose⟩,fun y w hw' hy =>
    same_sign_of_common_midpoint e V U y x w z hw' hz hy (hclose.trans (by norm_num))⟩

private theorem constant_sign {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) :
    anchoredSpectralBooleanReflection e V (fun _ => false) = 1 := by
  have hf : anchoredBooleanPacket (fun _ : Fin d => false) ∘ e = fun _ => (1:ℂ) := by
    funext l
    change anchoredBooleanPacket _ (e l)=1
    exact Fin.cases (motive:=fun j => anchoredBooleanPacket (fun _ : Fin d => false) j = 1) rfl (fun _ => rfl) (e l)
  rw [anchoredSpectralBooleanReflection,hf,Matrix.diagonal_one,mul_one]
  exact congrArg Subtype.val (mul_inv_cancel V)

/-- At the actual first scalar return v from the first 9/80 crossing σ,
the absolute half-date determines a unique anchored sign. A visit by 2σ
requires an affordable sign. The constant sign would give a scalar visit at v/2 before σ,
separated from σ by the full local-simulation width. -/
theorem gaussian_original_scalar_midpoint_sign :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let V := H.2.isHermitian.eigenvectorUnitary
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ (d : ℕ) (e : (Fin K → Bool) ≃ Fin (d+1)),
          let v := firstVisit H σ 0 (1/10)
          let U := unitaryEvolution H.val (v/2)
          ∃ x : Fin d → Bool,
            (∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19) ∧
            (∀ y : Fin d → Bool, ∀ w : ℂ, ‖w‖=1 → ‖U-w • anchoredSpectralBooleanReflection e V y‖ ≤ 1/5 → y=x) ∧
            (v ≤ 2*σ → x∈affordableSigns e V P) ∧
            (|σ-v/2| ≤ LocalPatches.localCrossingWidth K → ProjectiveCircuitSeparated K (1/25) (P/2)
              (anchoredSpectralBooleanReflection e V x)) ∧ (2*(σ-LocalPatches.localCrossingWidth K) ≤ v → x≠fun _ => false) := by
  filter_upwards [LocalPatches.gaussian_first_crossing_local_width,
    LocalPatches.gaussian_local_travel_at_error] with ω hw htravel
  filter_upwards [hw,htravel] with k hk htravel
  intro K u H V P
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hk
  have hσ₀ : 0<σ := (by dsimp [LocalPatches.localCrossingWidth]; positivity :
    (0:ℝ) ≤ LocalPatches.localCrossingWidth K).trans_lt hσ
  refine ⟨σ,hσ₀,hlevel,hpre,?_⟩
  intro d e v U
  have hv := firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)
  obtain ⟨x,⟨z,hz,hx⟩,huniq⟩ := scalar_visit_sign H e v hv.1.2
  refine ⟨x,⟨z,hz,hx⟩,huniq,?_,?_,?_⟩
  · intro hearly
    apply (mem_affordableSigns e V x).mpr
    intro hhard
    have hlow : orbitCircuitDistance H P (v/2) ≤ 9/80 := by
      rcases (show v/2 ≤ σ by linarith only [hearly]).lt_or_eq with h|h
      · exact (hpre _ ⟨by linarith only [hσ₀,hv.1.1],h⟩).le
      · rw [h,hlevel]
    exact hard_of_sign_shadow U _ hz (hx.trans (by norm_num)) hhard (9/80) (by norm_num)
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hlow)
  · intro hnear c hc C hC
    by_contra! hsmall
    have hfit := compose_error (n:=K) (s:=P/2) (δ:=1/19) (ε:=1/25) ⟨z,hz,hx⟩ ⟨c,hc,C,hC,hsmall⟩
    exact hnear.not_gt (htravel (1/19+1/25) (by norm_num) σ (v/2) hlevel.ge (P/2) le_rfl hfit)
  · intro hlate he
    rw [he,constant_sign] at hx
    have hfit : HasProjectiveCircuitApproximation K (1/10) 0 U :=
      ⟨z,hz,TwoQubitCircuit.one K,by rfl,by
        rw [TwoQubitCircuit.one_eval]
        change ‖unitaryEvolution H.val (v/2)-z • (1 : Register K)‖ ≤ 1/10
        exact hx.trans (by norm_num)⟩
    have hvpos : 0 < v := hσ₀.trans_le hv.1.1
    have hprior : v/2 < σ := by
      by_contra! ha
      have h := hv.2 ⟨ha,hfit⟩
      change v ≤ v/2 at h
      linarith only [h,hvpos]
    have hgap := htravel (1/10) (by norm_num) σ (v/2) hlevel.ge 0 (Nat.zero_le _) hfit
    rw [abs_of_nonneg (sub_nonneg.mpr hprior.le)] at hgap
    linarith only [hgap,hlate]

#print axioms scalar_visit_sign
#print axioms gaussian_original_scalar_midpoint_sign
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
