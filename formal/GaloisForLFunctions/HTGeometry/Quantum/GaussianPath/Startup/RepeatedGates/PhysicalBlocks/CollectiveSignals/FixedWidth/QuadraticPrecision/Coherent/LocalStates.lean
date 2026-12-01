import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.DisjointMoments
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison
import GaloisForLFunctions.HTGeometry.SiteFactorLeafTransport
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Trace-one probes supported on previously tested blocks -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {N : ℕ} {S T : Finset (Fin N)}

/-- A state supported away from a reading gives its infinite-temperature
expectation, including for non-Hermitian readings. -/
theorem disjoint_state_reading {ρ A : Reg N} (hd : Disjoint S T) (hρ : IsSiteSupported S ρ)
    (htr : ρ.trace=1) (hA : IsSiteSupported T A) :
    (ρ*A).trace=A.trace/(Fintype.card (Fin N → Bool):ℂ) := by
  have hD : (Fintype.card (Fin N → Bool):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (eq_div_iff hD).mpr
  rw [mul_comm,SpanningDensity.FixedHorizon.disjoint_trace_product hd hρ hA,htr,one_mul]

/-- A disjoint unitary W with real trace permits either imaginary
quadrature of its skew part to be added to a positive trace-one state.
Conjugating by 1+zW realizes the update and proves positivity. -/
theorem tilt_disjoint_state {ρ W : Reg N} (hd : Disjoint S T) (hs : IsSiteSupported S ρ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (ht : IsSiteSupported T W)
    (hW : W∈unitary (Reg N)) (hw : W.trace=(star W).trace)
    (z : ℂ) (hz : ‖z‖=1) (hzi : star z= -z) :
    let R := ρ+(z/2) • (ρ*(W-star W))
    R.PosSemidef ∧ R.trace=1 ∧ IsSiteSupported (S∪T) R := by
  intro R
  let M : Reg N := 1+z • W
  have hM : IsSiteSupported T M :=
    (IsSiteSupported.mono (empty_subset T) isSiteSupported_one).add (IsSiteSupported.complex_smul _ ht)
  have hzw : star z*z=1 := by rw [Complex.star_def,mul_comm,Complex.mul_conj',hz]; norm_num
  have hunit : (z • W)*star (z • W)=1 := by
    rw [star_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hzw,one_smul,(Unitary.mem_iff.mp hW).2]
  have hmul : M*star M=(1+1)+z • (W-star W) := by
    simp only [M,star_add,star_one,add_mul,mul_add,one_mul,mul_one,hunit]
    rw [star_smul,hzi,neg_smul,smul_sub]
    abel
  have hc := commute_of_isSiteSupported_disjoint hd hs hM
  have hR : (1/2:ℝ) • (M*ρ*star M)=R := by
    rw [←hc.eq,mul_assoc,hmul,←Complex.coe_smul]
    simp only [mul_add,mul_one,Matrix.mul_smul,smul_add,smul_smul,R]
    module
  have hL : IsSiteSupported T (W-star W) := by
    rw [sub_eq_add_neg]
    exact ht.add ht.conjTranspose.neg
  have hd0 := disjoint_state_reading hd hs htr hL
  rw [Matrix.trace_sub,hw,sub_self,zero_div] at hd0
  refine ⟨hR ▸ (hρ.mul_mul_conjTranspose_same M).smul (by norm_num : (0:ℝ)≤1/2),?_,?_⟩
  · simp only [R,Matrix.trace_add,Matrix.trace_smul,hd0,smul_zero,add_zero,htr]
  · have hρ' : IsSiteSupported (S∪T) ρ := hs.mono subset_union_left
    exact hρ'.add (IsSiteSupported.complex_smul _ (hρ'.matrix_mul (hL.mono subset_union_right)))

#print axioms tilt_disjoint_state
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
