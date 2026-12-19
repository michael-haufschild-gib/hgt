import GaloisForLFunctions.HilbertMetric.Kernels.FrameTransitions

/-!
# The leading comparison of lengths

A polynomial change of test directions using the target adjugate
recovers the whole Gram matrix of the transition as a normalized
length ratio. On a nonempty set of sites with a unital source at
least one test direction witnesses the full pole order.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open Filter Topology
variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

theorem leading_gram (h : Depth N L) (k : Depth n H) :
    (X:ℝ[X])^(2*lag L H) • ((frame N L).adjugate * metric n H * (frame N L).adjugateᵀ) =
      (X:ℝ[X])^(2*loss L) • gram (transition h k) := by
  have he : (X:ℝ[X])^lag L H • ((frame N L).adjugate * frame n H) =
      (X:ℝ[X])^loss L • transition h k := by
    rw [← mul_smul_comm,← transition_eq h k,← Matrix.mul_assoc,adjugate_mul,frame_det h,
      smul_mul_assoc,one_mul]
  have hg := congrArg gram he
  rw [gram_shift,gram_shift,image_gram] at hg
  exact hg

theorem measured_transition (h : Depth N L) (k : Depth n H) (t : ℝ) (v : ι → ℝ) :
    t^(2*lag L H) * form (metric n H) t (v ᵥ* atScale t (frame N L).adjugate) =
      t^(2*loss L) * form (gram (transition h k)) t v := by
  have he := congrArg (fun M => form M t v) (leading_gram h k)
  rwa [form_smul,form_smul,eval_pow,eval_pow,eval_X,form_congruence] at he

theorem witness [Nonempty ι] (h : Depth N L) (k : Depth n H) (hu : (1:VectorPolys ι) ∈ H) :
    ∃ i : ι, 0 < form (gram (transition h k)) 0 (Pi.single i 1) := by
  by_contra! hn
  apply transition_ne_zero h k hu
  ext i j
  have h1 := hn i
  rw [gram_form,single_vecMul,one_smul] at h1
  have hs := (entry_le _ j).trans h1
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

theorem pole [Nonempty ι] (h : Depth N L) (k : Depth n H) (hu : (1:VectorPolys ι) ∈ H) :
    ∃ i : ι, ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      let x := (atScale t (frame N L).adjugate).row i
      0 < form (metric N L) t x ∧
        a * form (metric N L) t x ≤ t^(2*lag L H) * form (metric n H) t x := by
  obtain ⟨i,hi⟩ := witness h k hu
  let a := form (gram (transition h k)) 0 (Pi.single i 1) / 2
  have ha : 0 < a := half_pos hi
  have hlt : a < form (gram (transition h k)) 0 (Pi.single i 1) := half_lt_self hi
  have ht := ((form_continuous (gram (transition h k)) (Pi.single i 1)).tendsto 0).eventually_const_lt hlt
  refine ⟨i,a,ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht hm
  have hn : t ≠ 0 := ht
  have he := measured_transition h k t (Pi.single i 1)
  rw [single_vecMul,one_smul] at he
  dsimp only
  rw [he,metric,adj_form (frame_det h),mul_comm a,two_mul,pow_add,← sq]
  have hp := sq_pos_of_ne_zero (pow_ne_zero (loss L) hn)
  exact ⟨hp,mul_le_mul_of_nonneg_left hm.le hp.le⟩

end
end HilbertMetric.PolynomialFrame
