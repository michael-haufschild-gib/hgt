import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Every rank is attained on one side of an isolated crossing -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- On a finite injectively labelled clock, every rank occurs. The sample
is half a spacing after a clock reading or before the earliest reading. -/
theorem sweep_ranks {J : Type*} [Fintype J] [Nonempty J] (τ : J→ℝ) {δ : ℝ}
    (hδ : 0<δ) (hsep : ∀ i j, i≠j → 2*δ ≤ |τ i-τ j|) (l : ℕ) (hl : l≤Fintype.card J) :
    ∃ j : J, ∃ t : ℝ, |t-τ j|=δ ∧ (univ.filter fun i => t<τ i).card=l := by
  classical
  let S j := univ.filter fun i => τ j<τ i
  have hj (j : J) : j∉S j := by simp [S]
  have hs (j : J) : (S j).card<Fintype.card J := by
    rw [←Finset.card_univ]
    exact card_lt_card ((ssubset_iff_subset_ne).mpr ⟨subset_univ _,fun he => hj j (he ▸ mem_univ j)⟩)
  let rank (j : J) : Fin (Fintype.card J) := ⟨(S j).card,hs j⟩
  have hanti {i j : J} (hh : τ i<τ j) : rank j<rank i := by
    change (S j).card<(S i).card
    apply card_lt_card
    apply (ssubset_iff_subset_ne).mpr
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,hh.trans (mem_filter.mp hx).2⟩,fun he => hj j ?_⟩
    rw [he]
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  have hin : Function.Injective rank := by
    intro i j hh
    by_contra hn
    have hτ : τ i≠τ j := by intro he; have h := hsep i j hn; rw [he,sub_self,abs_zero] at h; linarith only [h,hδ]
    rcases lt_or_gt_of_ne hτ with h|h
    · exact (hanti h).ne hh.symm
    · exact (hanti h).ne hh
  by_cases hlast : l=Fintype.card J
  · obtain ⟨j,_,hj'⟩ := exists_mem_eq_inf' (s:=univ) univ_nonempty τ
    refine ⟨j,τ j-δ,by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hδ],?_⟩
    have hh (i) : τ j-δ<τ i := (sub_lt_self _ hδ).trans_le (hj' ▸ inf'_le τ (mem_univ i))
    simp [hh,hlast]
  · have honto := (Fintype.bijective_iff_injective_and_card rank).mpr ⟨hin,by simp⟩
    obtain ⟨j,hj'⟩ := honto.2 ⟨l,by omega⟩
    refine ⟨j,τ j+δ,by rw [add_sub_cancel_left,abs_of_pos hδ],?_⟩
    have hh (i) : τ j+δ<τ i ↔ τ j<τ i := by
      constructor
      · exact fun h => (lt_add_of_pos_right _ hδ).trans h
      · intro h
        have hn : j≠i := fun he => h.ne (congrArg τ he)
        have hgap := hsep i j hn.symm
        rw [abs_of_pos (sub_pos.mpr h)] at hgap
        linarith only [hgap,hδ]
    simpa only [hh,S] using congrArg Fin.val hj'

#print axioms sweep_ranks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
