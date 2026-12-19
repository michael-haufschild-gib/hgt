import GaloisForLFunctions.HilbertMetric.Kernels.SourceProfile

/-!
# Triangle inequality for entire dimension profiles

Splitting the available delay between two comparisons gives a
bound on the dimension gained by the direct comparison. The first
drop bounds the gain per remaining step. Every step before the
comparison distance changes the dimension strictly.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Attenuation

variable [Fintype ι] [DecidableEq ι] {L H U V : Family ι} {m n p q : ℕ}

theorem recursion (h : Depth N L) (k : Depth n H) (m : ℕ) :
    gain L H m = gain L H (m+1) + drop L H m := by
  have := accounting h k m
  have := accounting h k (m+1)
  have := account_step h k m
  omega

theorem flat (h : Depth N L) (k : Depth n H) {m : ℕ} (e : drop L H m = 0) (p : ℕ) :
    drop L H (m+p) = 0 ∧ gain L H (m+p) = gain L H m := by
  induction p with
  | zero => exact ⟨e,rfl⟩
  | succ p ih =>
    have := diminishing h k (m+p)
    have := recursion h k (m+p)
    rw [← add_assoc]
    constructor <;> omega

theorem positive (h : Depth N L) (k : Depth n H) (m : ℕ) :
    0 < drop L H m ↔ m < lag L H := by
  constructor
  · intro hpos
    by_contra! he
    have := (extinction h k m).mpr he
    unfold drop at hpos
    omega
  intro hm
  by_contra! e
  have he := (flat h k (Nat.eq_zero_of_le_zero e) N).2
  have hx := (extinction h k (m+N)).mpr ((lag_bound h H).trans (Nat.le_add_left _ _))
  exact hm.not_ge ((extinction h k m).mp (he.symm.trans hx))

theorem largest (h : Depth N L) (k : Depth n H) (m : ℕ) :
    drop L H m ≤ drop L H 0 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (diminishing h k m).trans ih

theorem bounds (h : Depth N L) (k : Depth n H) (m : ℕ) :
    lag L H - m ≤ gain L H m ∧ gain L H m ≤ drop L H 0 * (lag L H - m) := by
  generalize hu : lag L H - m = p
  induction p generalizing m with
  | zero =>
    rw [(extinction h k m).mpr (by omega),mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  | succ p ih =>
    have := ih (m+1) (by omega)
    have := (positive h k m).mpr (by omega)
    have := largest h k m
    rw [recursion h k m,mul_add,mul_one]
    omega

theorem triangle (h : Depth N L) (k : Depth p H) (u : Depth q U) (m n : ℕ) :
    gain L H (m+n) ≤ gain L U m + gain U H n := by
  have hl : blend L H (m+n) ≤ blend L (blend U H n) m := by
    unfold blend
    rw [shift_join,shift_shift]
    exact sup_le_sup_left le_sup_right _
  have hs := monotone (mixture h k _) (mixture h (mixture u k n) _) hl
  have he := contraction h (depth u m) (depth (mixture u k n) m)
    (shift_mono (show U ≤ blend U H n from le_sup_left) m)
  rw [loss_shifted u,loss_shifted (mixture u k n)] at he
  change loss (blend L U m) + _ ≤ loss (blend L (blend U H n) m) + _ at he
  unfold gain
  omega

end Attenuation

end
end HilbertMetric.PolynomialFrame
