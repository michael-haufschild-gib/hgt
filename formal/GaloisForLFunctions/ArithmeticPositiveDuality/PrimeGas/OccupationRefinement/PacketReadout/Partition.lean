import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Apparatus
import GaloisForLFunctions.HTGeometry.TraceClassQuantumCorner

/-! # The partition function of the gas on the image of an arbitrary normalized splitter -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open ModeCapacities CoassociativeSplitting ContinuousLinearMap

def instrument (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) : Gas →ₗᵢ[ℂ] PairGas :=
  Classical.choose (device_isometry A hu hv)

private theorem instrument_apply (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (f : Gas) (d : ℕ+ × ℕ+) :
    instrument A hu hv f d = wave (device A u v) f d :=
  Classical.choose_spec (device_isometry A hu hv) f d

/-- The output pair has the same total energy as its input, even when the amplitude
modulus varies discontinuously with the apparatus settings. -/
theorem carries_heat (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (z : TracePoint) (f : Gas) (d : ℕ+ × ℕ+) :
    instrument A hu hv (gibbsOperator z f) d = heat z.val d.1 * heat z.val d.2 * instrument A hu hv f d := by
  rw [instrument_apply,instrument_apply,wave,wave,gibbsOperator_apply,heat_mul]
  ring

/-- Gibbs operator transported onto the physical image of the splitter in the pair space. -/
def routedGibbs (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (z : TracePoint) :
    PairGas →L[ℂ] PairGas :=
  let U := (instrument A hu hv).toContinuousLinearMap
  (U ∘L gibbsOperator z) ∘L U.adjoint

theorem routed_partition (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (z : TracePoint) :
    (routedGibbs A hu hv z).IsTraceClass ∧ opTrace (routedGibbs A hu hv z)=riemannZeta z.val := by
  let U := instrument A hu hv
  have cls : (gibbsOperator z).IsTraceClass :=
    (HilbertSchmidt.isHilbertSchmidt_diagOp _ _).comp_isTraceClass (HilbertSchmidt.isHilbertSchmidt_diagOp _ _)
  have h := _root_.RHTower.IsTraceClass.memSchattenClass_one cls
  refine ⟨(GaloisForLFunctions.HTGeometry.memSchattenClass_one_sandwich U.toContinuousLinearMap h).one_isTraceClass,?_⟩
  change opTrace ((U.toContinuousLinearMap ∘L gibbsOperator z) ∘L U.toContinuousLinearMap.adjoint)=_
  rw [GaloisForLFunctions.HTGeometry.opTrace_sandwich _ _ h,U.adjoint_comp_self]
  change opTrace (gibbsOperator z ∘L ContinuousLinearMap.id ℂ Gas)=_
  rw [ContinuousLinearMap.comp_id,partition_eq_zeta]

#print axioms carries_heat
#print axioms routed_partition

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
