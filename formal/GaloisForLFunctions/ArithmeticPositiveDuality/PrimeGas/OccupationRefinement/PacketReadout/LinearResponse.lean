import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Identification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.EnergySpan
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Logarithmic coordinates for all sequential amplitude moduli -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open UniversalResponse

/-- A multiplicative positive response is additive on energies and hence rational-linear. -/
def logAction (A : Response) : ℝ →ₗ[ℚ] ℝ :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun t => Real.log (W A (Real.exp t))
    map_zero' := by rw [Real.exp_zero,W_one,Real.log_one]
    map_add' := fun x y => by rw [Real.exp_add,W_mul A (Real.exp_pos x) (Real.exp_pos y),
      Real.log_mul (W_pos A (Real.exp_pos x)).ne' (W_pos A (Real.exp_pos y)).ne'] }

theorem action_apply (A : Response) (t : ℝ) : logAction A t=Real.log (W A (Real.exp t)) := rfl

theorem weight_from_action (A : Response) {x : ℝ} (hx : 0<x) :
    W A x=Real.exp (logAction A (Real.log x)) := by
  rw [action_apply,Real.exp_log hx,Real.exp_log (W_pos A hx)]

/-- Real positive amplitudes realize every rational-linear action on energies. -/
def fromAction (T : ℝ →ₗ[ℚ] ℝ) : Response :=
  ⟨fun x => (Real.exp (T (Real.log x)/2):ℂ),fun x hx y hy => by
    dsimp only
    rw [Real.log_mul hx.1.ne' hy.1.ne',map_add,add_div,Real.exp_add,Complex.ofReal_mul],
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)⟩

theorem weight_from_linear (T : ℝ →ₗ[ℚ] ℝ) {x : ℝ} (hx : 0<x) :
    W (fromAction T) x=Real.exp (T (Real.log x)) := by
  have modulus (a : ℝ) : ReferenceDuration.weight (fromAction T).val a=Real.exp (T (Real.log a)) := by
    change ‖(Real.exp (T (Real.log a)/2):ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,←Real.exp_add,add_halves]
  change ReferenceDuration.weight (fromAction T).val (x/(1+x))/ReferenceDuration.weight (fromAction T).val (1/(1+x))=_
  rw [modulus,modulus,←Real.exp_sub,←map_sub,←Real.log_div (div_pos hx (add_pos zero_lt_one hx)).ne'
    (one_div_pos.mpr (add_pos zero_lt_one hx)).ne',div_div_div_cancel_right₀ (add_pos zero_lt_one hx).ne',div_one]

theorem action_from_linear (T : ℝ →ₗ[ℚ] ℝ) (t : ℝ) : logAction (fromAction T) t=T t := by
  rw [action_apply,weight_from_linear T (Real.exp_pos t),Real.log_exp,Real.log_exp]

/-- Composition fixes exactly the restriction of the energy response to the rational prime-log span. -/
theorem fixes_span_iff (A : Response) : rationalLaw A ↔ ∀ t∈primeLogFullSpan, logAction A t=t := by
  rw [←integer_iff_rational]
  constructor
  · intro law t ht
    change t∈Submodule.span ℚ (Set.range (fun p : Nat.Primes => Real.log (p.val:ℝ))) at ht
    induction ht using Submodule.span_induction with
    | mem x h =>
      obtain ⟨p,rfl⟩ := h
      rw [action_apply,Real.exp_log (Nat.cast_pos.mpr p.property.pos),law _ p.property.pos]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul r x _ hx => rw [map_smul,hx]
  · intro fixed j hj
    have h : Real.log (j:ℝ)∈primeLogFullSpan := nat_mem_span ⟨j,hj⟩
    rw [weight_from_action A (Nat.cast_pos.mpr hj),fixed _ h,Real.exp_log (Nat.cast_pos.mpr hj)]

#print axioms action_from_linear
#print axioms fixes_span_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
