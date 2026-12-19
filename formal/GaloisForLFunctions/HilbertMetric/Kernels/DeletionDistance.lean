import GaloisForLFunctions.HilbertMetric.Kernels.DeletionChain
import GaloisForLFunctions.HilbertMetric.Kernels.MetricRestriction
import GaloisForLFunctions.HilbertMetric.Kernels.DirectedLag

/-!
# The common coarsening determines the delay

When two outside projections agree, a change of coordinates is needed
only in a single cyclic component. The directed distance equals the
drop in colength on passing to the sum of the two laws.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem join_test (h : Depth N L) (H : Family ι) (m : ℕ) :
    Absorbs L H m ↔ Absorbs L (L ⊔ H) m := by
  constructor
  · intro e x hx
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add]
    exact L.add_mem (h.1 _ _ hv) (e w hw)
  exact fun e x hx => e x (Submodule.mem_sup.mpr ⟨0,L.zero_mem,x,hx,zero_add _⟩)

theorem nested_delay (h : Depth N L) (k : Depth n H)
    (e : outside i L = outside i H) (hle : L ≤ H) (m : ℕ) :
    Absorbs L H m ↔ level i L ≤ m + level i H := by
  constructor
  · intro f
    have he := f _ (at_lateness k (mark i))
    rw [← mul_smul,← pow_add] at he
    exact lateness_le he
  intro hm x hx
  have hp := (lateness_iff h (mark i) (m+ level i H)).mp hm
  rw [pow_add,mul_smul] at hp
  rw [ancestor_class k e hle] at hx
  obtain ⟨y,hy,_,⟨p,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  change (X:ℝ[X])^m • (y+p • ((X:ℝ[X])^(level i H) • mark i)) ∈ L
  rw [smul_add,smul_comm _ p]
  exact L.add_mem (h.1 _ _ hy) (h.1 _ _ hp)

theorem levels (h : Depth N L) (k : Depth N H) (e : outside i L = outside i H) :
    lag L H + level i (L ⊔ H) = level i L := by
  have hs := h.join k
  have test (m) : lag L H ≤ m ↔ level i L ≤ m + level i (L ⊔ H) :=
    (lag_le_iff h H m).trans ((join_test h H m).trans
      (nested_delay h hs (outside_common e).symm le_sup_left m))
  have h₁ := (test _).mp le_rfl
  have h₂ := (test (level i L - level i (L ⊔ H))).mpr (by omega)
  have h₃ := level_anti h i (show L ≤ L ⊔ H from le_sup_left)
  omega

theorem distance (h : Depth N L) (k : Depth N H) (e : outside i L = outside i H) :
    lag L H + loss (L ⊔ H) = loss L := by
  have h₁ := level_size h i
  have h₂ := level_size (h.join k) i
  rw [outside_common e] at h₂
  have h₃ := levels h k e
  omega

theorem round_trip (h : Depth N L) (k : Depth N H) (e : outside i L = outside i H) :
    lag L H + lag H L + 2 * loss (L ⊔ H) = loss L + loss H := by
  have h₁ := distance h k e
  have h₂ := distance k h e.symm
  rw [sup_comm H L] at h₂
  omega

theorem reversible_iff (h : Depth N L) (k : Depth N H) (e : outside i L = outside i H) :
    lag L H = lag H L ↔ loss L = loss H := by
  have h₁ := distance h k e
  have h₂ := distance k h e.symm
  rw [sup_comm H L] at h₂
  omega
end Deletion

end
end HilbertMetric.PolynomialFrame
