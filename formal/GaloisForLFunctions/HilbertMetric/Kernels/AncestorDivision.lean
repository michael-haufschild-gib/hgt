import GaloisForLFunctions.HilbertMetric.Kernels.BranchCriterion
import GaloisForLFunctions.HilbertMetric.Kernels.ShiftBalance

/-!
# Ancestors by division by the common parameter

Moving s steps towards the root amounts to taking a colon by
X^s inside the given compatible law. This also converts a request
for a specific ancestor into a list of required signals.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable {L H U : Family ι} {o i : ι} {m n r : ℕ}


variable {s : ℕ}

def back (U H : Family ι) (s : ℕ) : Family ι where
  carrier := {x | x ∈ U ∧ (X:ℝ[X])^s • x ∈ H}
  zero_mem' := ⟨U.zero_mem,by rw [smul_zero];exact H.zero_mem⟩
  add_mem' hx hy := ⟨U.add_mem hx.1 hy.1,by rw [smul_add];exact H.add_mem hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨U.smul_mem c hx.1,by rw [smul_comm];exact H.smul_mem c hx.2⟩

theorem back_mono {F : Family ι} (e : F ≤ H) (U : Family ι) (s : ℕ) :
    back U F s ≤ back U H s := fun _ hx => ⟨hx.1,e hx.2⟩

theorem le_back (k : Depth n H) (e : H ≤ U) (s : ℕ) : H ≤ back U H s :=
  fun _ hx => ⟨e hx,k.1 _ _ hx⟩

theorem back_depth (k : Depth n H) (h : Depth N U) (e : H ≤ U) (s : ℕ) :
    Depth n (back U H s) := by
  refine ⟨fun p x hx => ⟨h.1 _ _ hx.1,?_⟩,fun x => le_back k e s (k.2 x)⟩
  rw [smul_comm]
  exact k.1 p _ hx.2

theorem back_shift [Fintype ι] [DecidableEq ι] (e : L ≤ U) (H : Family ι) (s : ℕ) :
    back U (H ⊔ shifted L s) s = back U H s ⊔ L := by
  refine le_antisymm ?_ (sup_le (back_mono le_sup_left U s) ?_)
  · intro x hx
    obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨z,hz,rfl⟩ := (shifted_read _ _ _).mp hw
    exact Submodule.mem_sup.mpr ⟨x-z,⟨U.sub_mem hx.1 (e hz),by
      rw [smul_sub,← he,add_sub_cancel_right];exact hv⟩,z,hz,sub_add_cancel _ _⟩
  intro x hx
  exact ⟨e hx,(show shifted L s ≤ H ⊔ shifted L s from le_sup_right)
    ((shifted_read _ _ _).mpr ⟨x,hx,rfl⟩)⟩

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem back_length (h : Depth N U) (k : Depth n H) (e : H ≤ U) (i : ι) (s : ℕ) :
    level i (back U H s) = max (level i U) (level i H - s) := by
  have hb := back_depth k h e s
  have test (a : ℕ) : level i (back U H s) ≤ a ↔ level i U ≤ a ∧ level i H ≤ s + a := by
    unfold level
    rw [lateness_iff hb,lateness_iff h,lateness_iff k,pow_add,mul_smul]
    rfl
  have f := (test _).mp le_rfl
  exact le_antisymm ((test _).mpr ⟨le_max_left _ _,by omega⟩) (by omega)

theorem back_iff (h : Depth N U) (o : ι) (e : Layer U r L) (f : Layer U (r+s) H) :
    H ≤ L ↔ back U H s = L := by
  obtain ⟨n,k,_⟩ := f.2.2.2
  obtain ⟨m,u,_⟩ := e.2.2.2
  have le := le_back k f.1 s
  have hb := back_depth k h f.1 s
  have he : level o (back U H s) = level o L := by
    rw [back_length h k f.1,f.level h,e.level h]
    omega
  have hs : outside o H = outside o (back U H s) :=
    le_antisymm (outside_mono o le) ((outside_mono o
      (show back U H s ≤ U from fun _ hx => hx.1)).trans (f.2.1 o).ge)
  refine ⟨fun a => le_antisymm ((coarsening_iff hb u hs le a).mpr he.ge)
    ((coarsening_iff u hb ((f.2.1 o).trans (e.2.1 o).symm) a le).mpr he.le),
    fun a => le.trans a.le⟩

end Deletion

end
end HilbertMetric.PolynomialFrame
