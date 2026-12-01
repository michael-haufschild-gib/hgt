import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.Variation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.CausalSupport
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Unequal.Geodesic

/-! # Testing ordered missing transfers of a physical gate word -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open Temporal
open private unitary_smul from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Unequal.Geodesic
noncomputable section
variable {N : ℕ}

/-- Each test matches a local output measurement to a local input flip. -/
structure WireTest (N : ℕ) where
  output : Fin N
  input : Fin N
  probe : unitary (Register N)
  flip : unitary (Register N)
  probe_supported : IsSiteSupported {output} probe.val
  flip_supported : IsSiteSupported {input} flip.val
  probe_self : IsSelfAdjoint probe.val
  flip_self : IsSelfAdjoint flip.val

def WireTest.pair (a : WireTest N) := (a.probe,a.flip)

/-- Missing transfers along the diagonal and above it bound the change
in the Bernoulli measurement. A projective fit pays four times its
error for the whole list, regardless of how many wires are tested. -/
theorem missing_transfer_variation (U : unitary (Register N)) (C : TwoQubitCircuit N)
    (z : ℂ) (hz : ‖z‖=1) (L : List (WireTest N))
    (hmiss : ∀ a∈L, a.output∉inputs (circuitWord C) a.input)
    (hp : L.Pairwise fun a b => b.output∉inputs (circuitWord C) a.input ∧ a.input≠b.input) :
    let tests := L.map WireTest.pair
    ‖star U.val*sandwichMean (1/2) tests U.val-star U.val*sandwichMean (1/4) tests U.val‖≤
      1/Real.sqrt 3+4*‖U.val-z • C.eval.val‖ := by
  intro tests
  let V : unitary (Register N) := ⟨z • C.eval.val,unitary_smul C.eval.2 hz⟩
  have hn : star z*z=1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
  have pull (a : WireTest N) : (conjugated V a.pair).1.val=star C.eval.val*a.probe.val*C.eval.val := by
    change star (z • C.eval.val)*a.probe.val*(z • C.eval.val)=_
    simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm z (star z),hn,one_smul]
  have flip (a : WireTest N) : (conjugated V a.pair).2.val=a.flip.val := rfl
  apply fit_variation U V tests
  · change ((L.map WireTest.pair).map (conjugated V)).Pairwise _
    rw [List.map_map,List.pairwise_map]
    apply hp.imp
    intro a b h
    change Commute (conjugated V a.pair).2.val (conjugated V b.pair).1.val ∧
      Commute (conjugated V a.pair).2.val (conjugated V b.pair).2.val
    rw [flip,pull,flip]
    exact ⟨(commute_of_absent C b.output a.input h.1 _ _ b.probe_supported a.flip_supported).symm,
      commute_of_isSiteSupported_disjoint (Finset.disjoint_singleton.mpr h.2) a.flip_supported b.flip_supported⟩
  · intro x hx
    obtain ⟨_,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    rw [pull,flip]
    have hc := commute_of_absent C a.output a.input (hmiss a ha) _ _ a.probe_supported a.flip_supported
    change star _=_
    simp only [star_mul,star_star,a.probe_self.star_eq,a.flip_self.star_eq]
    simpa only [mul_assoc] using hc.eq.symm

#print axioms missing_transfer_variation
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
