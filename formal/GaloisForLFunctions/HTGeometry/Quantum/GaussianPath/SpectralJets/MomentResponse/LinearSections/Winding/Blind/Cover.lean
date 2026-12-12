import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! # From one-sided angular estimates to a full interval

A bound starting at each point of a set controls any interval of
the same length. Take starting points approaching the infimum. -/

open Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section

private theorem cell {S : Set ℝ} {R p : ℝ} (hp : 0 ≤ p)
    (h : ∀ a ∈ S, volume.real (S ∩ Icc a (a+R)) ≤ p)
    (x : ℝ) : volume.real (S ∩ Icc x (x+R)) ≤ p := by
  let A := S ∩ Icc x (x+R)
  rcases A.eq_empty_or_nonempty with he|hn
  · change volume.real A ≤ p
    rwa [he,measureReal_empty]
  have hlow : BddBelow A := ⟨x,fun _ hu => hu.2.1⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,hε'⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hε)
  let B := S ∩ Icc a (a+R)
  let C := Icc (sInf A) a
  have hsub : A ⊆ B ∪ C := by
    intro u hu
    rcases le_total u a with hl|hl
    · exact Or.inr ⟨csInf_le hlow hu,hl⟩
    exact Or.inl ⟨hu.1,hl,hu.2.2.trans (add_le_add_left ha.2.1 R)⟩
  have hf : volume (B ∪ C) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ (show volume (Icc (sInf A) (a+R)) ≠ ⊤ from measure_Icc_lt_top.ne)
    rintro u (hu | hu)
    · exact ⟨(csInf_le hlow ha).trans hu.2.1,hu.2.2⟩
    exact ⟨hu.1,hu.2.trans (ha.2.2.trans (add_le_add_left ha.2.1 R))⟩
  apply (measureReal_mono hsub hf).trans ((measureReal_union_le B C).trans _)
  apply add_le_add (h a ha.1)
  rw [show C = Icc (sInf A) a from rfl,Real.volume_real_Icc_of_le (csInf_le hlow ha)]
  linarith only [hε']

/-- No regularity of the tested set or of the good starting points
is needed. The radius is allowed to depend on the set. -/
theorem cover {S : Set ℝ} (hs : S ⊆ Icc (0:ℝ) 1) {R b : ℝ} (hr : 0 < R)
    (hr' : R ≤ 1) (hb : 0 ≤ b)
    (h : ∀ a ∈ S, volume.real (S ∩ Icc a (a+R)) ≤ b*R) :
    volume.real S ≤ 2*b := by
  let m := ⌊1/R⌋₊
  let x (i : Fin (m+1)) := (i.val:ℝ)*R
  let A (i : Fin (m+1)) := S ∩ Icc (x i) (x i+R)
  have hsub : S ⊆ ⋃ i, A i := by
    intro t ht
    have ht' := hs ht
    have h₀ := div_nonneg ht'.1 hr.le
    let i : Fin (m+1) := ⟨⌊t/R⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right ht'.2 hr.le))⟩
    refine mem_iUnion.mpr ⟨i,ht,(le_div_iff₀ hr).mp (Nat.floor_le h₀),?_⟩
    have hi := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t/R))
    rw [add_mul,one_mul] at hi
    exact hi.le
  have hf : volume (⋃ i, A i) ≠ ⊤ :=
    measure_ne_top_of_subset (iUnion_subset fun _ _ ht => hs ht.1) measure_Icc_lt_top.ne
  apply (measureReal_mono hsub hf).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (Finset.sum_le_sum fun i _ => cell (mul_nonneg hb hr.le) h (x i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,
    mul_comm b R,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  have hm : (m:ℝ)*R ≤ 1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  rw [add_mul,one_mul]
  linarith only [hm,hr']

#print axioms cover

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
