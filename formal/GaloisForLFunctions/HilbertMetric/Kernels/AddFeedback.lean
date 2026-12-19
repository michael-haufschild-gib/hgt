import GaloisForLFunctions.HilbertMetric.Kernels.StateResolvent

/-!
# A time step from two control settings

Cancelling the resolvent of the new control sends the combined response
space to the sum of the input space and the one-step image of all old
responses. No positivity or separation of control magnitudes is needed.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

theorem insert_seen (h : Depth N L) {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) :
    (seen h (insert t S)).map (cancelAt h t) =
      LinearMap.range (input L) ⊔ (seen h S).map (advance h) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,seen_le]
    intro s hs a
    rw [Submodule.mem_comap,cancel_other]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (show input L a ∈ LinearMap.range (input L) from ⟨a,rfl⟩)) ?_
    rcases Finset.mem_insert.mp hs with rfl|hs
    · rw [sub_self,zero_smul];exact Submodule.zero_mem _
    exact Submodule.mem_sup_right ((Submodule.map (advance h) (seen h S)).smul_mem _
      (show advance h (response h s a) ∈ (seen h S).map (advance h) from
        ⟨_,visible h hs a,rfl⟩))
  let P := (seen h (insert t S)).map (cancelAt h t)
  have hi (a : ι → ℝ) : input L a ∈ P :=
    ⟨_,visible h (Finset.mem_insert_self _ _) _,cancel_response h _ _⟩
  refine sup_le ?_ ?_
  · rintro _ ⟨a,rfl⟩
    exact hi a
  rw [Submodule.map_le_iff_le_comap,seen_le]
  intro s hs a
  have he : cancelAt h t (response h s a) ∈ P :=
    ⟨_,visible h (Finset.mem_insert_of_mem hs) _,rfl⟩
  rw [cancel_other,P.add_mem_iff_right (hi a)] at he
  have hn : s-t ≠ 0 := sub_ne_zero.mpr (by rintro rfl;exact ht hs)
  rw [Submodule.mem_comap]
  exact (P.smul_mem_iff hn).mp he

theorem cancel_commute (h : Depth N L) (t : ℝ) :
    (cancelAt h t).comp (advance h) = (advance h).comp (cancelAt h t) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,cancel_value,cancel_value,map_sub,map_smul]

end Memory

end
end HilbertMetric.PolynomialFrame
