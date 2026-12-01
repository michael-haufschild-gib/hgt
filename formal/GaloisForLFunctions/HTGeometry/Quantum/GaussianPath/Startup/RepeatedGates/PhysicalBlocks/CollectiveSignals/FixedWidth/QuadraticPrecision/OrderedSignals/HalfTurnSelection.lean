import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Selecting a prescribed total angle from an ordered family -/

namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
variable {J : Type*}

/-- Stop as soon as the accumulated nonnegative angles reach p. The
overshoot is at most the largest individual angle. -/
theorem prefix_angle (L : List J) (f : J → ℝ) {δ p : ℝ} (hδ : 0≤δ)
    (h : ∀ j∈L, 0≤f j ∧ f j≤δ) (hp : 0≤p) (hs : p≤(L.map f).sum) :
    ∃ A : List J, A <+: L ∧ p≤(A.map f).sum ∧ (A.map f).sum≤p+δ := by
  induction L generalizing p with
  | nil => exact ⟨[],List.prefix_rfl,hs,by simpa using add_nonneg hp hδ⟩
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    by_cases hstop : p≤f a
    · exact ⟨[a],⟨L,rfl⟩,by simpa using hstop,by simpa using ha.2.trans (le_add_of_nonneg_left hp)⟩
    · simp only [List.map_cons,List.sum_cons] at hs
      obtain ⟨A,⟨B,hB⟩,hlo,hhi⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (sub_nonneg.mpr (le_of_not_ge hstop)) (by linarith only [hs] : p-f a≤(L.map f).sum)
      refine ⟨a::A,⟨B,by simp only [List.cons_append,hB]⟩,?_,?_⟩ <;>
        simp only [List.map_cons,List.sum_cons] <;> linarith only [hlo,hhi]

/-- A uniform lower bound on each signal bounds the number of terms
needed for one prescribed rotation. -/
theorem length_angle (L : List J) (f : J → ℝ) {a : ℝ} (h : ∀ j∈L, a≤f j) :
    (L.length:ℝ)*a≤(L.map f).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hh := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,add_mul,one_mul]
    linarith only [hh,h j List.mem_cons_self]

#print axioms prefix_angle
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
