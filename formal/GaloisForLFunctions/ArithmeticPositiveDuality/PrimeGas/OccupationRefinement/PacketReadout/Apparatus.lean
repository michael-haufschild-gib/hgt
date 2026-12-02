import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Odds
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.UniversalResponse.Isometry
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Columns

/-! # Normalized routing with an arbitrary sequential amplitude -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset ModeCapacities UniversalResponse LossChannel NormalizedTime CoassociativeSplitting

/-- Actual kernel after normalizing each input column. -/
def device (A : Response) (u v : ℕ → ℝ) :=
  gained (gain (routing A.val u v)) (routing A.val u v)

theorem raw_weight (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (a b : ℕ+) :
    ‖routing A.val u v a b‖^2 = W A (branch u v a.val b.val) := (W_share A (branch_mem hu hv a b)).symm

theorem positive_mass (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    0 < mass (routing A.val u v) n := by
  let i : n.val.divisorsAntidiagonal := ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  let x := divisorsAntidiagonalFactors n i
  have pos : 0<‖routing A.val u v x.1 x.2‖^2 :=
    (raw_weight A hu hv x.1 x.2).symm ▸ W_pos A (branch_pos hu hv x.1 x.2)
  exact pos.trans_le (single_le_sum (f:=fun j : n.val.divisorsAntidiagonal =>
    ‖routing A.val u v (divisorsAntidiagonalFactors n j).1 (divisorsAntidiagonalFactors n j).2‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem device_isometry (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    isometric (device A u v) := by
  apply (gained_isometry_iff _ _).mpr
  intro n
  have pos := positive_mass A hu hv n
  rw [gain,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,
    Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

def stay (A : Response) (u v : ℕ → ℝ) (n : ℕ+) := ‖device A u v 1 n‖^2

theorem device_probability (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (a b : ℕ+) :
    ‖device A u v a b‖^2 = W A (branch u v a.val b.val)/mass (routing A.val u v) (a*b) :=
  (gained_probability (device_isometry A hu hv) a b).trans (congrArg (· / _) (raw_weight A hu hv a b))

theorem mass_sum (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    mass (routing A.val u v) n=∑ d∈n.val.divisorsAntidiagonal, W A (branch u v d.1 d.2) := by
  unfold mass
  rw [←sum_attach n.val.divisorsAntidiagonal (fun d : ℕ × ℕ => W A (branch u v d.1 d.2)),←univ_eq_attach]
  exact sum_congr rfl fun j _ => raw_weight A hu hv _ _

#print axioms device_isometry
#print axioms device_probability
#print axioms mass_sum

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
