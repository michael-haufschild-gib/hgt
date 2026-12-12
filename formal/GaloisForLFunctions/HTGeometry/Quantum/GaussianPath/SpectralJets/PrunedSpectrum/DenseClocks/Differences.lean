import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Layers

/-! # Expansion of integer differences in a dense grid -/

open Finset
open scoped Pointwise
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem slice_width {s : Finset (Word I)} {i : I} {k : ℕ}
    (h : (s.image (· i)).card ≤ k) (a : Word I) :
    (slice s i a).card ≤ k := by
  refine (card_le_card_of_injOn (· i) (t := s.image (· i))
    (fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1) ?_).trans h
  intro x hx y hy hxy
  funext l
  by_cases hl : l = i
  · exact hl.symm ▸ hxy
  have he := congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) l
  simpa only [drop,Function.update_of_ne hl] using he

private theorem diff_shadow (s : Finset (Word I)) (i : I) (j : ℕ) :
    shadow s i j - shadow s i j ⊆ shadow (s-s) i (2*j) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  have hx := (mem_filter.mp ha).2
  have hy := (mem_filter.mp hb).2
  have he : slice s i a - slice s i b ⊆ slice (s-s) i (a-b) := by
    intro p hp
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_sub.mp hp
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx'
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy'
    refine mem_filter.mpr ⟨mem_sub.mpr ⟨_,hx₁,_,hy₁,rfl⟩,?_⟩
    rw [←hx₂,←hy₂]
    funext l
    by_cases hl : l=i
    · subst l; simp [drop]
    simp only [drop,Function.update_of_ne hl,Pi.sub_apply]
  have hn : (-slice s i b).Nonempty := card_pos.mp (by rw [card_neg]; omega)
  have h := cauchy_davenport_of_isAddTorsionFree
    (card_pos.mp (Nat.zero_le j |>.trans_lt hx)) hn
  rw [card_neg,←sub_eq_add_neg] at h
  have ht := h.trans (card_le_card he)
  have hh : 2*j < (slice (s-s) i (a-b)).card := by omega
  obtain ⟨x,hx'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hh)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mp hx'⟩,hh⟩

private theorem diff_subgrid (k : ℕ) (u : Finset I) (s : Finset (Word I))
    (hw : ∀ i ∈ u, (s.image (· i)).card ≤ k)
    (hz : ∀ x ∈ s, ∀ i ∉ u, x i = 0) :
    2^u.card * s.card^2 ≤ (k+1)^u.card * (s-s).card := by
  induction u using Finset.induction_on generalizing s with
  | empty =>
    have h : s.card ≤ 1 := by
      refine card_le_one.mpr (fun x hx y hy => funext fun l => ?_)
      exact (hz x hx l (notMem_empty _)).trans (hz y hy l (notMem_empty _)).symm
    simp only [card_empty,pow_zero,one_mul]
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hh := card_pos.mpr (show (s-s).Nonempty from ⟨_,mem_sub.mpr ⟨x,hx,x,hx,rfl⟩⟩)
    simpa using (pow_le_pow_left' h 2).trans (show 1^2 ≤ (s-s).card by omega)
  | @insert i u hi ih =>
    let A j := shadow s i j
    have hw' (j) (l) (hl : l ∈ u) : ((A j).image (· l)).card ≤ k := by
      apply (card_le_card _).trans (hw l (mem_insert_of_mem hl))
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      exact mem_image.mpr ⟨x,hx,(Function.update_of_ne (ne_of_mem_of_not_mem hl hi) 0 x).symm⟩
    have hz' (j) (x) (hx : x ∈ A j) (l) (hl : l ∉ u) : x l = 0 := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      by_cases he : l = i
      · subst l; simp [drop]
      rw [drop,Function.update_of_ne he]
      exact hz y hy l (by simp only [mem_insert,he,hl,or_self,not_false_eq_true])
    have hc := layer_cauchy k (fun j => (shadow s i j).card)
    rw [sum_shadow _ _ _ (slice_width (hw i (mem_insert_self ..)))] at hc
    have hsum : 2^u.card * (∑ j ∈ range k, weight j*(A j).card^2) ≤
        (k+1)^u.card * (s-s).card := by
      apply le_trans _ (Nat.mul_le_mul_left _ (weighted_shadow (s-s) i k))
      rw [mul_sum,mul_sum]
      refine sum_le_sum (fun j _ => ?_)
      rw [mul_left_comm,mul_left_comm ((k+1)^u.card)]
      apply Nat.mul_le_mul_left
      exact (ih (A j) (hw' j) (hz' j)).trans
        (Nat.mul_le_mul_left _ (card_le_card (diff_shadow s i j)))
    rw [card_insert_of_notMem hi,pow_succ,pow_succ (k+1) u.card,mul_assoc]
    apply (Nat.mul_le_mul_left _ hc).trans
    rw [←mul_assoc, mul_comm (2^u.card),mul_assoc,mul_comm ((k+1)^u.card),mul_assoc]
    exact Nat.mul_le_mul_left _ hsum

/-- Each coordinate takes at most k values. At density exp(−o(d))
and large k, pairwise differences recover the full doubling factor
in the exponential rate. -/
theorem difference_grid (s : Finset (Word I)) {k : ℕ}
    (hw : ∀ i, (s.image (· i)).card ≤ k) :
    2^Fintype.card I * s.card^2 ≤ (k+1)^Fintype.card I * (s-s).card := by
  simpa only [card_univ] using diff_subgrid k univ s (fun i _ => hw i)
    (fun _ _ i hi => False.elim (hi (mem_univ i)))

#print axioms difference_grid
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
