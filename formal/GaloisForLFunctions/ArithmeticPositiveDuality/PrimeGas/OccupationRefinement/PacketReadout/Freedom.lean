import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.LinearResponse
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Composition
import GaloisForLFunctions.HTGeometry.ExpNatIrrational
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Exact freedom of amplitude weights beyond particle-composition measurements -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open ModeCapacities UniversalResponse

/-- Prescribe one energy reading outside a subspace while keeping every reading inside it. -/
theorem prescribe (S : ℝ →ₗ[ℚ] ℝ) (V : Submodule ℚ ℝ) {t : ℝ} (outside : t∉V) (b : ℝ) :
    ∃ T : ℝ →ₗ[ℚ] ℝ, (∀ v∈V, T v=S v) ∧ T t=b := by
  obtain ⟨C,compl⟩ := V.exists_isCompl
  let P := V.projection C compl
  have inSpan : P t∈V := Submodule.projection_apply_mem compl t
  have nz : t-P t≠0 := sub_ne_zero.mpr fun eqn => outside (eqn.symm ▸ inSpan)
  let c := (b-S t)/(t-P t)
  let T : ℝ →ₗ[ℚ] ℝ := S+c • (LinearMap.id-P)
  have eval (v : ℝ) : T v=S v+c*(v-P v) := rfl
  refine ⟨T,?_,?_⟩
  · intro v hv
    have fixed : P v=v := Submodule.projection_apply_of_mem_left compl hv
    rw [eval,fixed,sub_self,mul_zero,add_zero]
  · rw [eval,show c*(t-P t)=b-S t from div_mul_cancel₀ _ nz]
    ring

/-- At a positive odds value, the admissible readings form a singleton if some integer
power is rational, and the entire positive real axis otherwise. Each response acts
on the full gas and passes particle composition at every positive choice of capacities. -/
theorem possible_weights {x : ℝ} (hx : 0<x) (y : ℝ) :
    (∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧ W A x=y) ↔
      0<y ∧ (rationalPower x → y=x) := by
  have atOne : positive (fun _ : ℕ => (1:ℝ)) := fun _ => zero_lt_one
  constructor
  · rintro ⟨A,passesAll,read⟩
    have law := (composition_iff A atOne atOne).mp (passesAll _ _ atOne atOne)
    refine ⟨read ▸ W_pos A hx,fun power => ?_⟩
    rw [←read,weight_from_action A hx,(fixes_span_iff A).mp law _ ((log_span_iff hx).mpr power),Real.exp_log hx]
  · rintro ⟨hy,forced⟩
    have existsT : ∃ T : ℝ →ₗ[ℚ] ℝ, (∀ v∈primeLogFullSpan, T v=v) ∧ T (Real.log x)=Real.log y := by
      by_cases h : Real.log x∈primeLogFullSpan
      · exact ⟨LinearMap.id,fun _ _ => rfl,congrArg Real.log (forced ((log_span_iff hx).mp h)).symm⟩
      · exact prescribe LinearMap.id primeLogFullSpan h _
    obtain ⟨T,fix,hit⟩ := existsT
    have law : rationalLaw (fromAction T) := (fixes_span_iff _).mpr
      (fun v hv => (action_from_linear T v).trans (fix v hv))
    refine ⟨fromAction T,fun _ _ hu hv => (composition_iff _ hu hv).mpr law,?_⟩
    rw [weight_from_linear T hx,hit,Real.exp_log hy]

theorem exp_neg_one_outside : ¬rationalPower (Real.exp (-1)) := by
  rintro ⟨k,q,h⟩
  have cast : (k.val:ℤ)≠0 := by exact_mod_cast k.ne_zero
  have neg : -(k.val:ℤ)≠0 := neg_ne_zero.mpr cast
  apply GaloisForLFunctions.RHTower.exp_int_irrational neg
  refine ⟨q,h.symm.trans ?_⟩
  rw [←Real.exp_nat_mul,Int.cast_neg,Int.cast_natCast,mul_neg_one]

/-- Even the physical share exp(-1) can have any prescribed positive squared amplitude
without changing the validity of a single particle-composition test. -/
theorem arbitrary_at_exp_neg_one (y : ℝ) :
    (∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧
      ReferenceDuration.weight A.val (Real.exp (-1))=y) ↔ 0<y := by
  have pos := Real.exp_pos (-1)
  have share : Real.exp (-1)∈Shares := ⟨pos,Real.exp_le_one_iff.mpr (by norm_num)⟩
  simp only [←W_share _ share,possible_weights pos,exp_neg_one_outside,false_implies,and_true]

#print axioms possible_weights
#print axioms arbitrary_at_exp_neg_one

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
