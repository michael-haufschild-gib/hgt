import GaloisForLFunctions.HilbertMetric.Kernels.StateEvolution
import GaloisForLFunctions.HilbertMetric.Kernels.StateGeometry

/-!
# Reversible realization on precisely the missing directions

The state-input map is an orthogonal automorphism. Equality of states
is equivalently equality of all future outputs on silence. The latter
test needs at most the original precision many samples.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def combined (h : Depth N L) (x y : State L × (ι → ℝ)) :=
  scalar h x.1 y.1 + x.2 ⬝ᵥ y.2

theorem conserves (h : Depth N L) (x y : State L × (ι → ℝ)) :
    combined h (tick h x) (tick h y) = combined h x y := by
  obtain ⟨x,a⟩ := x
  obtain ⟨y,b⟩ := y
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  obtain ⟨w,rfl⟩ := L.mkQ_surjective y
  rw [tick_mk,tick_mk]
  simp only [combined,scalar_mk]
  exact balance _ _ _ _ _ _

theorem zero_test (h : Depth N L) (x : State L × (ι → ℝ)) : combined h x x = 0 ↔ x = 0 := by
  rw [combined,add_eq_zero_iff_of_nonneg (scalar_nonnegative _ _) (real_nonneg _),
    scalar_definite,dotProduct_self_eq_zero]
  exact ⟨fun e => Prod.ext e.1 e.2,fun e => by subst x;exact ⟨rfl,rfl⟩⟩

theorem reversible (h : Depth N L) : Function.Bijective (tick h) := by
  letI := h.finite
  have hi : Function.Injective (tick h) := by
    intro x y he
    have hz : tick h (x-y) = 0 := by rw [map_sub,he,sub_self]
    rw [← sub_eq_zero,← zero_test h,← conserves,zero_test]
    exact hz
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem silent (h : Depth N L) (x : State L) :
    tick h (x,0) = (advance h x,observe h x) := by
  change (advance h x + input L 0,observe h x + direct N L 0) = _
  rw [map_zero,map_zero,add_zero,add_zero]

theorem no_hidden (h : Depth N L) {n : ℕ} {x : State L}
    (hx : (advance h ^ n) x = 0) (e : ∀ j < n, observe h ((advance h ^ j) x) = 0) :
    x = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero] at hx;exact hx
  | succ n ih =>
    rw [pow_succ] at hx
    have hc : ∀ j < n, observe h ((advance h ^ j) (advance h x)) = 0 := by
      intro j hj
      have he := e (j+1) (Nat.succ_lt_succ hj)
      rw [pow_succ] at he
      exact he
    have hz := ih hx hc
    have ho : observe h x = 0 := by
      have he := e 0 (Nat.zero_lt_succ _)
      rw [pow_zero] at he
      exact he
    have hu : tick h (x,0) = tick h 0 := by rw [silent,hz,ho,map_zero];rfl
    exact congrArg Prod.fst ((reversible h).1 hu)

/-- Equality of the next N outputs on silence is the exact state equivalence. -/
theorem observable (h : Depth N L) (x y : State L) :
    (∀ j < N, observe h ((advance h ^ j) x) = observe h ((advance h ^ j) y)) ↔ x = y := by
  refine ⟨fun e => sub_eq_zero.mp (no_hidden h (n := N) ?_ ?_),fun e => e ▸ fun _ _ => rfl⟩
  · rw [nilpotent,LinearMap.zero_apply]
  intro j hj
  rw [map_sub,map_sub,e j hj,sub_self]

end Memory

end
end HilbertMetric.PolynomialFrame
