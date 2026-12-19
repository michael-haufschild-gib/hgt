import GaloisForLFunctions.HilbertMetric.Kernels.ProfileTriangle

/-!
# Width from one shared projection

When the projected readings of a second source are included in
those of the first, its dimension profile drops by at most the
number of omitted sites per step. One omission fixes the entire
profile from the delay alone.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Attenuation

variable [Fintype ι] [DecidableEq ι] {L H U V : Family ι} {m n p q : ℕ}

variable {S : Finset ι}

/-- The second source introduces no new projected readings. -/
theorem unchanged (k : Depth n H) (e : onSites H S ≤ onSites L S) (m : ℕ) :
    onSites (blend L H m) S = onSites L S := by
  unfold onSites blend
  rw [Submodule.map_sup]
  exact sup_eq_left.mpr ((Submodule.map_mono (shifted_le k m)).trans e)

theorem changes_shift (h : Depth N L) (H : Family ι) (S : Finset ι) (m : ℕ) :
    shifted (Omission.changes (blend L H m) S) 1 ≤ Omission.changes (blend L H (m+1)) S := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (shifted_read _ _ _).mp hx
  rw [Omission.changes,Submodule.mem_comap,Omission.put_mul,step h]
  exact (show shifted (blend L H m) 1 ≤ L ⊔ shifted (blend L H m) 1 from le_sup_right)
    ((shifted_read _ _ _).mpr ⟨_,hy,rfl⟩)

theorem width (h : Depth N L) (k : Depth n H) (e : onSites H S ≤ onSites L S) (m : ℕ) :
    drop L H m ≤ Fintype.card ι - S.card := by
  have f := Omission.depth (mixture h k m) S
  have g := Omission.depth (mixture h k (m+1)) S
  have a := monotone (depth f 1) g (changes_shift h H S m)
  rw [loss_shifted f,mul_one,Fintype.card_coe,Finset.card_compl] at a
  have b := account_step h k m
  rw [Omission.split_loss (mixture h k (m+1)) S,Omission.split_loss (mixture h k m) S,
    unchanged k e,unchanged k e] at b
  omega

theorem volume_bounds (h : Depth N L) (k : Depth n H) (e : onSites H S ≤ onSites L S) (m : ℕ) :
    lag L H - m ≤ gain L H m ∧
      gain L H m ≤ (Fintype.card ι - S.card) * (lag L H - m) :=
  ⟨(bounds h k m).1,(bounds h k m).2.trans (Nat.mul_le_mul_right _ (width h k e 0))⟩

theorem one_missing (h : Depth N L) (k : Depth n H) (e : onSites H S ≤ onSites L S)
    (hs : Fintype.card ι = S.card + 1) (m : ℕ) :
    gain L H m = lag L H - m := by
  obtain ⟨a,b⟩ := volume_bounds h k e m
  rw [hs,Nat.add_sub_cancel_left,one_mul] at b
  exact le_antisymm b a

theorem bound_on_weight (h : Depth N L) (k : Depth n H) (e : onSites H S ≤ onSites L S)
    (m : ℕ) (hm : lag L H ≤ m) :
    loss L ≤ loss (L ⊔ H) + (Fintype.card ι - S.card) * m := by
  have ha := (volume_bounds h k e 0).2
  rw [gain,blend,shifted,Nat.sub_zero] at ha
  have hb := ha.trans (Nat.mul_le_mul_left _ hm)
  omega

end Attenuation

end
end HilbertMetric.PolynomialFrame
