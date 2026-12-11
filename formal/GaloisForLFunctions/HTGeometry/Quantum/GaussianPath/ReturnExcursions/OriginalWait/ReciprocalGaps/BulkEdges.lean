import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ThermodynamicEdges.FirstExit

/-! # Quantitative bulk of partners separated from one extreme energy -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Filter MeasureTheory Real FirstAscent.ThermodynamicEdges
open scoped Topology Classical
variable {I : Type*} [Fintype I] [Nonempty I]

/-- An extreme with magnitude at least half the bandwidth is separated from
the centered bulk. The second moment pays for every omitted index. -/
theorem bulk_partners (E : I → ℝ) :
    let W := univ.sup' univ_nonempty E-univ.inf' univ_nonempty E
    0<W → ∃ a : I, ∃ S : Finset I, S=univ.filter (fun j => |E j|≤W/8) ∧
      (∀ j∈S, j≠a ∧ 3*W/8≤|E a-E j|) ∧
      ((univ \ S).card:ℝ)*W^2 ≤ 64*(∑ j, E j^2) := by
  intro W hW
  let S := univ.filter fun j => |E j|≤W/8
  obtain ⟨a,_,ha⟩ := univ.exists_max_image (fun j => |E j|) univ_nonempty
  obtain ⟨p,_,hp⟩ := exists_mem_eq_sup' univ_nonempty E
  obtain ⟨q,_,hq⟩ := exists_mem_eq_inf' univ_nonempty E
  have hwidth : W=E p-E q := by dsimp only [W]; rw [hp,hq]
  have hanchor : W/2≤|E a| := by
    rw [hwidth]
    linarith only [le_abs_self (E p),neg_le_abs (E q),ha p (mem_univ p),ha q (mem_univ q)]
  refine ⟨a,S,rfl,?_,?_⟩
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    have htri := abs_add_le (E a-E j) (E j)
    rw [sub_add_cancel] at htri
    constructor
    · rintro rfl
      linarith only [hanchor,hj',hW]
    · linarith only [htri,hanchor,hj']
  · let B := univ \ S
    have hsmall : (B.card:ℝ)*(W/8)^2 ≤ ∑ j∈B, E j^2 := by
      calc _ = ∑ _∈B, (W/8)^2 := by simp only [sum_const,nsmul_eq_mul]
           _ ≤ _ := sum_le_sum fun j hj => by
             have hn := (mem_sdiff.mp hj).2
             have hlt : W/8< |E j| := lt_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_univ j,he⟩)
             simpa only [sq_abs] using pow_le_pow_left₀ (by linarith only [hW]) hlt.le 2
    have hall := sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun j _ _ => sq_nonneg (E j))
    change (B.card:ℝ)*W^2≤_
    linarith only [hsmall.trans hall]

#print axioms bulk_partners
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
