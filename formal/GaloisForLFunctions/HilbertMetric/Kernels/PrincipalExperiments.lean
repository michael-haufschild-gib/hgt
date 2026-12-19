import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticReadout
import GaloisForLFunctions.HilbertMetric.Kernels.SubfamilyVolumes

/-!
# Restricting an analytic experiment to some sites

Taking a principal submatrix preserves comparison in quadratic form,
analyticity, nonnegativity and regularity off the collision.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

def retain (G : Path ι) (S : Finset ι) : Path S :=
  fun t => (G t).submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] in
theorem Entries.retain (p : Entries G) (S : Finset ι) : Entries (LocalGram.retain G S) :=
  fun i j => p i.val j.val

omit [DecidableEq ι] in
theorem Nonnegative.retain (g : Nonnegative G) (S : Finset ι) :
    Nonnegative (LocalGram.retain G S) := by
  filter_upwards [g] with t ht
  have hm : (LocalGram.retain G S t).PosSemidef := (psd ht.1 ht.2).submatrix Subtype.val
  have he := posSemidef_iff_dotProduct_mulVec.mp hm
  refine ⟨?_,fun x => ?_⟩
  · have hs := he.1
    rwa [IsHermitian,conjTranspose_eq_transpose_of_trivial] at hs
  · have hx := he.2 x
    rwa [star_trivial] at hx

omit [DecidableEq ι] in
theorem Dominated.retain (d : Dominated G H) (g : Nonnegative G) (h : Nonnegative H)
    (S : Finset ι) : Dominated (LocalGram.retain G S) (LocalGram.retain H S) := by
  obtain ⟨c,hc⟩ := d
  refine ⟨c,?_⟩
  filter_upwards [g,h,hc] with t hg hh ht x
  have he : (c^2 • H t - G t).PosSemidef := by
    apply psd
    · rw [transpose_sub,transpose_smul,hg.1,hh.1]
    intro y
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,sub_nonneg]
    exact ht y
  have e : (c^2 • LocalGram.retain H S t - LocalGram.retain G S t).PosSemidef :=
    he.submatrix Subtype.val
  have hx := (posSemidef_iff_dotProduct_mulVec.mp e).2 x
  rwa [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    sub_nonneg] at hx

theorem regular_part (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (S : Finset ι) :
    ∃ᶠ t in 𝓝 (0:ℝ), (retain G S t).det ≠ 0 := by
  intro e
  obtain ⟨t,⟨ht,hg⟩,hz⟩ := (((invertible p u).and g).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  have hp : (G t).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨(psd hg.1 hg.2).isHermitian,?_⟩
    intro x hx
    rw [star_trivial]
    exact positive_at hg.1 hg.2 ht x hx
  have hs : (retain G S t).PosDef := hp.submatrix Subtype.val_injective
  exact hz hs.det_pos.ne'

end LocalGram

end
end HilbertMetric.PolynomialFrame
