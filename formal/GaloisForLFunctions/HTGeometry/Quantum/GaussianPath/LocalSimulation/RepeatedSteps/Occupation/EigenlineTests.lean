import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.FrameColumns
import GaloisForLFunctions.HTGeometry.ObserverInvisibleRayPreservation

/-! # Physical power observations in the relative energy coordinates -/

open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
noncomputable section
variable {J I : Type}
private abbrev Mat (J : Type) := Matrix J J ℂ

/-- The unique turn modulo one representing a unit complex number. -/
def circleTurn (z : Circle) : UnitAddCircle := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm z

theorem circleTurn_spec (z : Circle) : (circleTurn z).toCircle = z := by
  rw [←AddCircle.homeomorphCircle_apply one_ne_zero]
  exact (AddCircle.homeomorphCircle (T:=1) one_ne_zero).apply_symm_apply z

def energyTurn (E : J → ℝ) (i : J) (t : ℝ) : UnitAddCircle :=
  circleTurn ⟨anchorPhase E i t,mem_sphere_zero_iff_norm.mpr (by
    rw [anchorPhase,Complex.norm_exp]; simp [Complex.mul_re])⟩

theorem energyTurn_spec (E : J → ℝ) (i : J) (t : ℝ) :
    ((energyTurn E i t).toCircle : ℂ) = anchorPhase E i t :=
  congrArg Subtype.val (circleTurn_spec _)

theorem continuous_energyTurn (E : J → ℝ) (i : J) : Continuous (energyTurn E i) := by
  apply (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm.continuous.comp
  apply Continuous.subtype_mk
  unfold anchorPhase
  fun_prop

theorem energyTurn_record (E : J → ℝ) (i : J) (a t : ℝ) (n : ℕ) :
    energyTurn E i (a+(n:ℝ)*t) = energyTurn E i a + n • energyTurn E i t := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simp only [AddCircle.toCircle_add,AddCircle.toCircle_nsmul,Circle.coe_mul,Circle.coe_pow,
    energyTurn_spec,anchorPhase]
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  push_cast
  ring

variable [Fintype J] [DecidableEq J] [DecidableEq I]

/-- Testing the phased operator on each selected physical eigenvector gives
one common phase for all selected columns at the original operator error. -/
theorem fits_eigenlines (H : selfAdjoint (Mat J)) (ρ : I → J) (r : I)
    (t : ℝ) (W : Mat J) {e : ℝ}
    (hfit : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖unitaryEvolution H.val t - c • W‖ ≤ e) :
    let hH := H.2.isHermitian
    let θ (i : I) := energyTurn hH.eigenvalues (ρ i) t
    let u (i : I) := hH.eigenvectorBasis (ρ i)
    columnFits u (fun i => Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) W (u i))
      (relativeUnitPhasePacket r (fun i => θ i.val - θ r)) e := by
  classical
  intro hH θ u
  obtain ⟨c,hc,hf⟩ := hfit
  have hc₀ : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  let c' := circleTurn ⟨c⁻¹,mem_sphere_zero_iff_norm.mpr (by rw [norm_inv,hc,inv_one])⟩
  have hc' : ((c').toCircle : ℂ) = c⁻¹ := congrArg Subtype.val (circleTurn_spec _)
  refine ⟨c'+θ r,fun i => ?_⟩
  have hθ : relativeUnitPhasePacket r (fun j => θ j.val-θ r) i = θ i-θ r := by
    by_cases hi : i=r
    · subst i; simp [relativeUnitPhasePacket]
    · simp [relativeUnitPhasePacket,hi]
  rw [hθ,show c'+θ r+(θ i-θ r)=c'+θ i by abel,
    AddCircle.toCircle_add,Circle.coe_mul,hc']
  have heig : H.val *ᵥ ⇑(u i) = (hH.eigenvalues (ρ i):ℂ) • ⇑(u i) := by
    dsimp only [u]
    simpa only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Complex.coe_algebraMap] using hH.mulVec_eigenvectorBasis (ρ i)
  let U := unitaryEvolution H.val t
  have hd := (c⁻¹ • U-W).l2_opNorm_mulVec (u i)
  have hu : ‖u i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 _
  have hdist : ‖c⁻¹ • U-W‖ ≤ e := by
    rw [show c⁻¹ • U-W=c⁻¹ • (U-c • W) by rw [smul_sub,smul_smul,inv_mul_cancel₀ hc₀,one_smul],
      norm_smul,norm_inv,hc,inv_one,one_mul]
    exact hf
  change ‖WithLp.toLp 2 ((c⁻¹ • U-W) *ᵥ (u i))‖ ≤ ‖c⁻¹ • U-W‖ * ‖u i‖ at hd
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,QuantumAlg.unitaryEvolution_mulVec_of_eigenvector heig,
    WithLp.toLp_sub,WithLp.toLp_smul,WithLp.toLp_smul,smul_smul,hu,mul_one] at hd
  change ‖(c⁻¹*((energyTurn hH.eigenvalues (ρ i) t).toCircle : ℂ)) • u i -
    WithLp.toLp 2 (W *ᵥ (u i))‖ ≤ e
  rw [energyTurn_spec]
  exact hd.trans hdist

#print axioms fits_eigenlines
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
