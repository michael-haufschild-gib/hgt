import GaloisForLFunctions.HilbertMetric.Kernels.InputAction
import GaloisForLFunctions.HilbertMetric.Kernels.LagMetric
import GaloisForLFunctions.HilbertMetric.Kernels.FrameTransitions

/-!
# Comparison by a delayed intertwiner

A change of state preserving the labelled input after m advances
exists exactly at the delays allowed by metric comparison. Its value
on every history is forced. Minimal changes compose with the same
excess delay as the polynomial changes of frame.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L H U : Family ι} {m n d : ℕ}

def Delayed (h : Depth N L) (k : Depth n H) (m : ℕ) (F : State H →ₗ[ℝ] State L) :=
  (∀ x, F (advance k x) = advance h (F x)) ∧
  ∀ a, F (input H a) = (advance h ^ m) (input L a)

def postpone (m : ℕ) : End ℝ (VectorPolys ι) :=
  (X:ℝ[X])^m • (LinearMap.id : End ℝ (VectorPolys ι))

theorem postpone_shift (m : ℕ) (v : VectorPolys ι) :
    postpone m ((X:ℝ[X]) • v) = (X:ℝ[X]) • postpone m v :=
  smul_comm ((X:ℝ[X])^m) (X:ℝ[X]) v

theorem delayed_iff (h : Depth N L) (k : Depth n H) (m : ℕ) (F : State H →ₗ[ℝ] State L) :
    Delayed h k m F ↔ OnInputs h k (postpone m) F := by
  simp only [Delayed,OnInputs,input_mk,advance_pow]
  rfl

theorem Delayed.history {h : Depth N L} {k : Depth n H} {F : State H →ₗ[ℝ] State L}
    (hf : Delayed h k m F) (v : VectorPolys ι) :
    F (H.mkQ v) = L.mkQ ((X:ℝ[X])^m • v) :=
  ((delayed_iff h k m F).mp hf).histories (postpone_shift m) v

theorem delay_test (h : Depth N L) (k : Depth n H) (m : ℕ) :
    (∃! F, Delayed h k m F) ↔ lag L H ≤ m := by
  simp only [delayed_iff]
  rw [action_criterion h k _ (postpone_shift m),lag_le_iff h]
  rfl

/-- Minimal change of state from H to L, with labelled inputs. -/
def route (h : Depth N L) (k : Depth n H) : State H →ₗ[ℝ] State L :=
  ((delay_test h k _).mpr (le_refl (lag L H))).exists.choose

theorem route_delay (h : Depth N L) (k : Depth n H) :
    Delayed h k (lag L H) (route h k) :=
  ((delay_test h k _).mpr (le_refl (lag L H))).exists.choose_spec

theorem route_history (h : Depth N L) (k : Depth n H) (v : VectorPolys ι) :
    route h k (H.mkQ v) = L.mkQ ((X:ℝ[X])^(lag L H) • v) :=
  (route_delay h k).history v

theorem route_comp (h : Depth N L) (k : Depth n H) (u : Depth d U) :
    (route h k).comp (route k u) =
      (advance h ^ (lag L H + lag H U - lag L U)).comp (route h u) := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := U.mkQ_surjective z
  rw [LinearMap.comp_apply,route_history,route_history,LinearMap.comp_apply,route_history,
    advance_pow,← mul_smul,← mul_smul,← pow_add,← pow_add,
    Nat.sub_add_cancel (lag_triangle h k U)]

variable [Fintype ι] [DecidableEq ι]

theorem delay_metric (h : Depth N L) (k : Depth n H) (m : ℕ) :
    (∃! F, Delayed h k m F) ↔ ∀ t : ℝ, |t| ≤ 1 → ∀ x,
      t^(2*m) * form (metric n H) t x ≤ form (metric N L) t x :=
  (delay_test h k m).trans (lag_interval h k m)

theorem delay_frame (h : Depth N L) (k : Depth n H) (m : ℕ) :
    (∃! F, Delayed h k m F) ↔
      ∃ S, frame N L * S = (X:ℝ[X])^m • frame n H :=
  (delay_test h k m).trans ((lag_le_iff h H m).trans (absorbs_iff_divides h k m))
end Memory

end
end HilbertMetric.PolynomialFrame
