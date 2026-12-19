import GaloisForLFunctions.HTGeometry.Distinctions.OptimalAllocationAcrossTiles

/-!
# Signed and unsigned nearest quantization

Odd grid spacing produces consecutive bins with exactly the prescribed integer radius. Clipping reconstructed values back to the sample range preserves that bound.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

/-- Odd quantizer spacing gives symmetric error on signed and unsigned data. -/
def label (d : ℕ) (x : ℤ) := (x + d) / (2 * (d : ℤ) + 1)

def centre (d : ℕ) (j : ℤ) := j * (2 * (d : ℤ) + 1)

def clip (lo hi x : ℤ) := max lo (min hi x)

/-- The cell around every reconstruction value is an exact integer interval. -/
theorem cell (d : ℕ) (x j : ℤ) :
    label d x = j ↔ |x - centre d j| ≤ d := by
  rw [label,Int.ediv_eq_iff_of_pos (by omega),abs_le,centre]
  omega

theorem cell_bound (d : ℕ) (x : ℤ) :
    |x - centre d (label d x)| ≤ d := (cell d x _).mp rfl

theorem clipping (lo hi x y : ℤ) : |clip lo hi x - clip lo hi y| ≤ |x - y| := by
  unfold clip
  rw [abs_le]
  have a := le_abs_self (x - y)
  have b := neg_le_abs (x - y)
  omega

theorem reconstruction (d : ℕ) (lo hi x : ℤ) :
    |clip lo hi x - clip lo hi (centre d (label d x))| ≤ d :=
  (clipping _ _ _ _).trans (cell_bound d x)

theorem exact_reconstruction (lo hi x : ℤ) :
    clip lo hi (centre 0 (label 0 x)) = clip lo hi x := by
  simp [label,centre]

/-- Each value has exactly one label achieving the requested bound
before clipping. This includes the endpoints of every bin. -/
theorem exactly_one_label (d : ℕ) (x : ℤ) :
    ∃! j, |x - centre d j| ≤ d :=
  ⟨_,cell_bound d x,fun j k => ((cell d x j).mpr k).symm⟩

theorem byte_bound (d : ℕ) (x : Fin 256) :
    |(x.val : ℤ) - clip 0 255 (centre d (label d x.val))| ≤ d := by
  have k : clip 0 255 x.val = (x.val : ℤ) := by unfold clip; omega
  simpa only [k] using reconstruction d 0 255 x.val

theorem pcm_bound (d : ℕ) (x : Fin 65536) :
    |((x.val : ℤ) - 32768) -
      clip (-32768) 32767 (centre d (label d (x.val - 32768 : ℤ)))| ≤ d := by
  have k : clip (-32768) 32767 (x.val - 32768 : ℤ) = (x.val - 32768 : ℤ) := by
    unfold clip
    omega
  simpa only [k] using reconstruction d (-32768) 32767 (x.val - 32768 : ℤ)

/-- The positive endpoint d of the central cell attains the bound. -/
theorem sharp_quantizer (d : ℕ) :
    |(d : ℤ) - centre d (label d d)| = d := by
  have h : label d d = 0 := (cell d d 0).mpr (by simp [centre])
  rw [h]
  simp [centre]

#print axioms cell
#print axioms cell_bound
#print axioms clipping
#print axioms reconstruction
#print axioms exact_reconstruction
#print axioms exactly_one_label
#print axioms byte_bound
#print axioms pcm_bound
#print axioms sharp_quantizer

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
