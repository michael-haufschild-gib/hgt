import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Order
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod

/-! # Forcing ordered transfers at bounded distances

Group the selected receivers in consecutive intervals. Every
receiver except a highest one has an invisible higher neighbor.
The distance and direction take only finitely many values. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
open RepeatedGates.Temporal RepeatedGates.Temporal.Feedback
open RepeatedGates.Temporal.Feedback.ComponentOrder
noncomputable section

variable {N : ℕ}
variable {n D : ℕ}

/-- The measured input is d+1 sites from the output. Clip only
at the two ends, which can always be discarded. -/
def source (d : ℕ) (b : Bool) (e : Fin (n+1)) : Fin (n+2) :=
  if b then ⟨min (e.val+(d+1)) (n+1),by omega⟩ else ⟨e.val-(d+1),by omega⟩

def invisible (w : Calls (n+2)) (d : ℕ) (b : Bool) (s : Finset (Fin (n+1))) :=
  ∀ i ∈ s, ∀ j ∈ s,
    j.castSucc ∉ inputs w (source d b i) ∨ i.castSucc ∉ inputs w (source d b j)

private theorem near {i j : Fin (n+2)} (hd : 0<D) (hi : i.val<n+1)
    (h : i.val/D=j.val/D) (hne : i≠j) :
    ∃ e : Fin (n+1), ∃ q : Fin D × Bool, e.castSucc=i ∧ source q.1.val q.2 e=j := by
  let e : Fin (n+1) := ⟨i.val,hi⟩
  have hi' : e.castSucc=i := Fin.ext rfl
  have h₁ := Nat.mod_lt i.val hd
  have h₂ := Nat.mod_lt j.val hd
  have h₃ := Nat.mod_add_div i.val D
  have h₄ := Nat.mod_add_div j.val D
  rw [h] at h₃
  have hn : i.val ≠ j.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · refine ⟨e,(⟨j.val-i.val-1,by omega⟩,true),hi',Fin.ext ?_⟩
    simp only [source,if_true,e]; omega
  refine ⟨e,(⟨i.val-j.val-1,by omega⟩,false),hi',Fin.ext ?_⟩
  simp only [source,Bool.false_eq_true,if_false,e]; omega

/-- Pair the highest wire of each interval with every lower one.
Neither the list nor its orientation has to be fixed in advance. -/
theorem nearby (w : Calls (n+2)) (B : ℕ) (hD : 0<D) :
    ∃ s : Fin D × Bool → Finset (Fin (n+1)),
      (∀ q, invisible w q.1.val q.2 (s q)) ∧
      B*(n+2) ≤ B*redundant w + 2*w.length +
        B*2^B * ((n+1)/D+2+∑ q, (s q).card) := by
  classical
  obtain ⟨f,T,hf,hr,hc⟩ := ranked w B
  let U := T.filter fun i => i.val < n+1
  let A := U.filter fun i => ∀ j ∈ U, j.val/D=i.val/D → f j≤f i
  have hA : A.card ≤ (n+1)/D+1 := by
    rw [←card_range ((n+1)/D+1)]
    apply card_le_card_of_injOn fun i => i.val/D
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt)))
    intro i hi j hj he
    have h₁ := mem_filter.mp hi
    have h₂ := mem_filter.mp hj
    exact hf ((h₂.2 i h₁.1 he).antisymm (h₁.2 j h₂.1 he.symm))
  let x (q : Fin D × Bool) := source (n:=n) q.1.val q.2
  let s (q : Fin D × Bool) := univ.filter fun e =>
    x q e ∈ T ∧ f (x q e)<f e.castSucc
  have hl (q) : invisible w q.1.val q.2 (s q) := by
    intro i hi j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hj).2
    rcases le_total (f i.castSucc) (f j.castSucc) with h|h
    · exact Or.inl fun he => (h₂.trans_le h).not_ge (hr _ h₁ _ he)
    exact Or.inr fun he => (h₄.trans_le h).not_ge (hr _ h₃ _ he)
  let M (q : Fin D × Bool) := (s q).image (x q)
  have hT : T ⊆ insert (Fin.last (n+1)) A ∪ univ.biUnion M := by
    intro i hi
    by_cases ha : i.val < n+1
    · have hu : i ∈ U := mem_filter.mpr ⟨hi,ha⟩
      by_cases hb : i ∈ A
      · exact mem_union_left _ (mem_insert_of_mem hb)
      have hn : ¬∀ j ∈ U, j.val/D=i.val/D → f j≤f i :=
        fun he => hb (mem_filter.mpr ⟨hu,he⟩)
      push Not at hn
      obtain ⟨j,hj,he,hlt⟩ := hn
      obtain ⟨e,q,he',hs⟩ := near hD (mem_filter.mp hj).2 he
        (by rintro rfl; exact lt_irrefl _ hlt)
      have hx : x q e=i := hs
      apply mem_union_right _
      refine mem_biUnion.mpr ⟨q,mem_univ _,mem_image.mpr ⟨e,?_,hx⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,by rw [hx,he'];exact ⟨hi,hlt⟩⟩
    exact mem_union_left _ (mem_insert.mpr (Or.inl (Fin.ext (by
      rw [Fin.val_last];omega))))
  have hM : (univ.biUnion M).card ≤ ∑ q, (s q).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  refine ⟨s,hl,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  have h₁ := (card_le_card hT).trans (card_union_le ..)
  have h₂ := card_insert_le (Fin.last (n+1)) A
  omega

#print axioms nearby

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers
