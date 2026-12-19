import GaloisForLFunctions.HilbertMetric.Kernels.SpaceOfUpdates

/-!
# The last rank increase measures the freedom of all minimal updates

At a nonempty set of admissible controls, remove any one control.
The rank lost is exactly the dimension of the space on which the
orthogonal completion remains arbitrary. It vanishes at the first
plateau, independently of the actual positions of the controls.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

theorem free_dimension (h : Depth N L) (hs : S.Nonempty) :
    finrank ℝ (freePorts h S) = finrank ℝ (reach h S.card) -
      finrank ℝ (reach h (S.card-1)) := by
  letI := h.finite
  rw [freePorts,freedom (port_definite h S),specified_size h hs,finrank_prod,finrank_pi,
    size_seen]
  omega

theorem measured_freedom (h : Depth N L) (hs : Admissible S) {t : ℝ} (ht : t ∈ S) :
    finrank ℝ (freePorts h S) =
      (samples N L S).rank - (samples N L (S.erase t)).rank := by
  have he : Admissible (S.erase t) := fun x hx y hy =>
    hs _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy)
  rw [free_dimension h ⟨_,ht⟩,rank_controls h hs,rank_controls h he,
    show (S.erase t).card = S.card-1 from by have := Finset.card_erase_add_one ht;omega]

theorem free_zero (h : Depth N L) (hs : S.Nonempty) :
    finrank ℝ (freePorts h S) = 0 ↔ horizon h < S.card := by
  letI := h.finite
  have hn := Finset.card_pos.mpr hs
  rw [free_dimension h hs,Nat.sub_eq_zero_iff_le]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk,Nat.succ_sub_one,Nat.lt_succ_iff,← stable_iff]
  exact ⟨Submodule.eq_of_le_of_finrank_le (grow h k),fun he => by rw [he]⟩

theorem specified_full (h : Depth N L) (hs : S.Nonempty) :
    specified h S = ⊤ ↔ horizon h < S.card := by
  letI := h.finite
  rw [← free_zero h hs,freePorts,freedom (port_definite h S),
    Nat.sub_eq_zero_iff_le,Submodule.eq_top_iff_finrank_eq]
  exact ⟨fun e => e.ge,fun e => le_antisymm (Submodule.finrank_le _) e⟩

end Memory

end
end HilbertMetric.PolynomialFrame
