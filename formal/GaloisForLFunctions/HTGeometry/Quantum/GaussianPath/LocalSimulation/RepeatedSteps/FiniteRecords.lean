import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Laboratory
import GaloisForLFunctions.HTGeometry.HaferkampContinuousCircuitImageCompactness
import GaloisForLFunctions.HTGeometry.ConstitutiveSelfDualFactorizationMatrixRay
import Mathlib.Topology.Maps.Proper.Basic

/-! # Uniform finite records against a step circuit with free initial alignment -/

open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
open TwoQubitArchitecture
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K : ℕ}

/-- The zeroth observation removes the freely chosen initial unitary
at a cost of at most one more copy of the original error. -/
private theorem remove_alignment (W B : unitary (Reg K)) (U : ℕ → Reg K) (h₀ : U 0=1)
    {e : ℝ} (hf : ∀ n, ∃ z : ℂ, ‖z‖=1 ∧ ‖U n-z • (W.val^n*B.val)‖≤e) :
    ∀ n, ∃ z : ℂ, ‖z‖=1 ∧ ‖U n-z • (W.val^n)‖≤2*e := by
  obtain ⟨c,hc,hbase⟩ := hf 0
  rw [h₀,pow_zero,one_mul] at hbase
  have hn : c≠0 := fun h => zero_ne_one (by simpa only [h,norm_zero] using hc)
  have hB : ‖B.val-c⁻¹ • (1:Reg K)‖≤e := calc
    _ = ‖c • (B.val-c⁻¹ • (1:Reg K))‖ := by rw [norm_smul,hc,one_mul]
    _ = ‖1-c • B.val‖ := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hn,one_smul,norm_sub_rev]
    _ ≤ e := hbase
  intro n
  obtain ⟨z,hz,hh⟩ := hf n
  refine ⟨z*c⁻¹,by rw [norm_mul,norm_inv,hz,hc,inv_one,one_mul],?_⟩
  have hm : z • (W.val^n*B.val)-(z*c⁻¹) • W.val^n=
      z • (W.val^n*(B.val-c⁻¹ • (1:Reg K))) := by
    rw [mul_sub,Matrix.mul_smul,mul_one,smul_sub,smul_smul]
  calc
    ‖U n-(z*c⁻¹) • W.val^n‖ ≤ ‖U n-z • (W.val^n*B.val)‖+
        ‖z • (W.val^n*B.val)-(z*c⁻¹) • W.val^n‖ := by
      simpa only [dist_eq_norm] using dist_triangle (U n) (z • (W.val^n*B.val)) ((z*c⁻¹) • W.val^n)
    _ ≤ 2*e := by
      rw [hm,norm_smul,hz,one_mul,CStarRing.norm_mem_unitary_mul _ (pow_mem W.2 n)]
      linarith only [hh,hB]

/-- Compactness supplies one finite list of observation dates excluding
all step circuits in the budget, with any initial unitary. -/
theorem finite_record (U : ℕ → Reg K) (h₀ : U 0=1) (s : ℕ) (e : ℝ)
    (hfail : ∀ C : TwoQubitCircuit K, C.gateCount ≤ s →
      ¬ ∀ n, ∃ z : ℂ, ‖z‖=1 ∧ ‖U n-z • (C.eval.val^n)‖≤2*e) :
    ∃ N : ℕ, ∀ C : TwoQubitCircuit K, C.gateCount ≤ s → ∀ B : unitary (Reg K),
      ∃ n≤N, ∀ z : ℂ, ‖z‖=1 → e<‖U n-z • (C.eval.val^n*B.val)‖ := by
  classical
  let Step := ↥(circuitImageAtMost K s)
  let Y := Step × unitary (Reg K)
  letI : CompactSpace Step := isCompact_iff_compactSpace.mp (isCompact_circuitImageAtMost K s)
  letI : CompactSpace (unitary (Reg K)) := isCompact_iff_compactSpace.mp isCompact_matrixUnitaryGroup
  let loss (n : ℕ) (p : Y × Circle) := ‖U n-(p.2:ℂ) • (p.1.1.val.val^n*p.1.2.val)‖
  let miss (n : ℕ) : Set Y := (Prod.fst '' {p : Y × Circle | loss n p≤e})ᶜ
  have ho (n : ℕ) : IsOpen (miss n) := by
    have hc : Continuous (loss n) := by
      dsimp only [loss,Y,Step]
      fun_prop
    exact (isClosedMap_fst_of_compactSpace _ (isClosed_le hc continuous_const)).isOpen_compl
  have hm (n : ℕ) (y : Y) : y∈miss n ↔ ∀ z : ℂ, ‖z‖=1 →
      e<‖U n-z • (y.1.val.val^n*y.2.val)‖ := by
    constructor
    · intro h z hz
      exact lt_of_not_ge fun he => h ⟨(y,⟨z,mem_sphere_zero_iff_norm.mpr hz⟩),
        he,rfl⟩
    · rintro h ⟨⟨y',z⟩,hle,rfl⟩
      exact (h z (Circle.norm_coe z)).not_ge hle
  have cover : univ ⊆ ⋃ n, miss n := by
    intro y _
    obtain ⟨C,hC,he⟩ := mem_circuitImageAtMost_iff.mp y.1.property
    by_contra ha
    apply hfail C hC
    apply remove_alignment C.eval y.2 U h₀
    intro n
    have h : y∉miss n := fun h => ha (mem_iUnion.mpr ⟨n,h⟩)
    rw [hm] at h
    push Not at h
    simpa only [he] using h
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover miss ho cover
  refine ⟨S.sup id,fun C hC B => ?_⟩
  let y : Y := (⟨C.eval,mem_circuitImageAtMost_iff.mpr ⟨C,hC,rfl⟩⟩,B)
  obtain ⟨n,ht⟩ := mem_iUnion.mp (hS (mem_univ y))
  obtain ⟨hn,hfit⟩ := mem_iUnion.mp ht
  exact ⟨n,Finset.le_sup (f:=id) hn,(hm n y).mp hfit⟩

#print axioms finite_record
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
