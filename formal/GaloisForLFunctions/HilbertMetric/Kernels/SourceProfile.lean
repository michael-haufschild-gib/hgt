import GaloisForLFunctions.HilbertMetric.Kernels.ShiftBalance
import GaloisForLFunctions.HilbertMetric.Kernels.DirectedLag

/-!
# A second source at variable amplitude

The dimension gained by adjoining a delayed source vanishes exactly
at its comparison distance. Each unit of further delay costs weakly
fewer dimensions than the preceding one.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Attenuation

variable [Fintype ι] [DecidableEq ι] {L H U V : Family ι} {m n p q : ℕ}

def blend (L H : Family ι) (m : ℕ) := L ⊔ shifted H m

def gain (L H : Family ι) (m : ℕ) := loss L - loss (blend L H m)

def drop (L H : Family ι) (m : ℕ) := gain L H m - gain L H (m+1)

theorem mixture (h : Depth N L) (k : Depth n H) (m : ℕ) : Depth N (blend L H m) :=
  ⟨((h.raise_order (le_max_left N (n+m))).join
      ((depth k m).raise_order (le_max_right N (n+m)))).1,
    fun x => (show L ≤ blend L H m from le_sup_left) (h.2 x)⟩

theorem shifted_le (h : Depth N L) (m : ℕ) : shifted L m ≤ L := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (shifted_read _ _ _).mp hx
  exact h.1 _ _ hy

theorem step (h : Depth N L) (H : Family ι) (m : ℕ) :
    blend L H (m+1) = L ⊔ shifted (blend L H m) 1 := by
  unfold blend
  rw [shift_join,shift_shift,← sup_assoc,sup_eq_left.mpr (shifted_le h _),add_comm m]

theorem thinning (h : Depth N L) (k : Depth n H) (m : ℕ) :
    blend L H (m+1) ≤ blend L H m := by
  rw [step h]
  exact sup_le le_sup_left (shifted_le (mixture h k m) _)

theorem accounting (h : Depth N L) (k : Depth n H) (m : ℕ) :
    gain L H m + loss (blend L H m) = loss L :=
  Nat.sub_add_cancel (monotone h (mixture h k m) le_sup_left)

theorem account_step (h : Depth N L) (k : Depth n H) (m : ℕ) :
    loss (blend L H (m+1)) = loss (blend L H m) + drop L H m := by
  have := accounting h k m
  have := accounting h k (m+1)
  have := monotone (mixture h k _) (mixture h k _) (thinning h k m)
  unfold drop
  omega

theorem diminishing (h : Depth N L) (k : Depth n H) (m : ℕ) :
    drop L H (m+1) ≤ drop L H m := by
  have he := contraction h (depth (mixture h k (m+1)) 1) (depth (mixture h k m) 1)
    (shift_mono (thinning h k m) 1)
  rw [← step h,← step h,loss_shifted (mixture h k m),loss_shifted (mixture h k (m+1))] at he
  have := account_step h k m
  have := account_step h k (m+1)
  omega

theorem stationary (h : Depth N L) (H : Family ι) (m : ℕ) :
    blend L H m = L ↔ lag L H ≤ m := by
  rw [lag_le_iff h,blend,sup_eq_left]
  constructor
  · exact fun e x hx => e ((shifted_read _ _ _).mpr ⟨x,hx,rfl⟩)
  intro e x hx
  obtain ⟨y,hy,rfl⟩ := (shifted_read _ _ _).mp hx
  exact e _ hy

theorem extinction (h : Depth N L) (k : Depth n H) (m : ℕ) :
    gain L H m = 0 ↔ lag L H ≤ m := by
  rw [← stationary h]
  refine ⟨fun hz => ?_,fun e => by rw [gain,e,Nat.sub_self]⟩
  by_contra hn
  have := strict h (mixture h k m) (lt_of_le_of_ne le_sup_left (Ne.symm hn))
  unfold gain at hz
  omega

end Attenuation

end
end HilbertMetric.PolynomialFrame
