import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Relative volumes of compact open subgroups are ratios of indices.
These ratios multiply under subdivision and transport by conjugation. -/

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G]

theorem relIndex_ne_zero_of_compact_open [TopologicalSpace G] [IsTopologicalGroup G]
    {K L : Subgroup G} (hK : IsCompact (K : Set G)) (hL : IsOpen (L : Set G)) :
    L.relIndex K ≠ 0 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hopen : IsOpen ((L.subgroupOf K : Subgroup K) : Set K) := hL.preimage continuous_subtype_val
  letI : Finite (K ⧸ L.subgroupOf K) := Subgroup.quotient_finite_of_isOpen (L.subgroupOf K) hopen
  exact Subgroup.index_ne_zero_of_finite

def relativeVolume (K₀ K : Subgroup G) : ℝ := (K₀.relIndex K : ℝ) / (K.relIndex K₀)

theorem relativeVolume_self (K₀ : Subgroup G) : relativeVolume K₀ K₀ = 1 := by
  simp [relativeVolume, Subgroup.relIndex_self]

theorem relativeVolume_pos {K₀ K : Subgroup G} (h₁ : K₀.relIndex K ≠ 0) (h₂ : K.relIndex K₀ ≠ 0) :
    0 < relativeVolume K₀ K :=
  div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₁)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₂))

theorem relativeVolume_eq_relIndex_mul {K₀ K L : Subgroup G} (hLK : L ≤ K) (hL : L.relIndex K₀ ≠ 0) :
    relativeVolume K₀ K = L.relIndex K * relativeVolume K₀ L := by
  have E1 : K₀.relIndex L * L.relIndex K = (L ⊓ K₀).relIndex (K ⊓ K₀) * K₀.relIndex K := by
    have a := Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_left : L ⊓ K₀ ≤ L) hLK
    have b := Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right K₀ hLK)
      (inf_le_left : K ⊓ K₀ ≤ K)
    rw [Subgroup.inf_relIndex_left] at a
    rw [Subgroup.inf_relIndex_left] at b
    rw [a, ← b]
  have E2 : (L ⊓ K₀).relIndex (K ⊓ K₀) * K.relIndex K₀ = L.relIndex K₀ := by
    have b := Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right K₀ hLK)
      (inf_le_right : K ⊓ K₀ ≤ K₀)
    rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right] at b
    exact b
  have hc : (L ⊓ K₀).relIndex (K ⊓ K₀) ≠ 0 := fun h => hL (by rw [← E2, h, zero_mul])
  unfold relativeVolume
  have hc' : ((L ⊓ K₀).relIndex (K ⊓ K₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have E1' : (K₀.relIndex L : ℝ) * L.relIndex K = (L ⊓ K₀).relIndex (K ⊓ K₀) * K₀.relIndex K := by
    exact_mod_cast E1
  have E2' : ((L ⊓ K₀).relIndex (K ⊓ K₀) : ℝ) * K.relIndex K₀ = L.relIndex K₀ := by
    exact_mod_cast E2
  have key : (L.relIndex K : ℝ) * ((K₀.relIndex L : ℝ) / (L.relIndex K₀)) =
      (K₀.relIndex K : ℝ) / (K.relIndex K₀) := by
    calc (L.relIndex K : ℝ) * ((K₀.relIndex L : ℝ) / (L.relIndex K₀))
        = ((K₀.relIndex L : ℝ) * L.relIndex K) / (L.relIndex K₀) := by ring
      _ = (((L ⊓ K₀).relIndex (K ⊓ K₀) : ℝ) * K₀.relIndex K) /
            (((L ⊓ K₀).relIndex (K ⊓ K₀) : ℝ) * K.relIndex K₀) := by rw [E1', E2']
      _ = (K₀.relIndex K : ℝ) / (K.relIndex K₀) := by
            rw [mul_div_mul_left _ _ hc']
  exact key.symm

theorem relativeVolume_map_conj (g : G) (K₀ K : Subgroup G) :
    relativeVolume (K₀.map (MulAut.conj g).toMonoidHom) (K.map (MulAut.conj g).toMonoidHom) =
      relativeVolume K₀ K := by
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  unfold relativeVolume
  rw [Subgroup.relIndex_map_map_of_injective _ _ hinj, Subgroup.relIndex_map_map_of_injective _ _ hinj]


end Subgroup

#print axioms Subgroup.relativeVolume_eq_relIndex_mul
