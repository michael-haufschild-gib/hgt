import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.RationalClocks

/-! # Extracting pairwise incommensurable dates from a bounded clock capacity -/
open Finset Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
noncomputable section

private def clockSetoid : Setoid ℝ where
  r := sameClock
  iseqv := ⟨fun _ => ⟨1,Nat.one_pos,1,Nat.one_pos,rfl⟩,fun {x y} h => by
    obtain ⟨a,ha,b,hb,he⟩ := h
    exact ⟨b,hb,a,ha,he.symm⟩,fun {x y z} h₁ h₂ => by
    obtain ⟨a,ha,b,hb,h⟩ := h₁
    obtain ⟨c,hc,d,hd,h'⟩ := h₂
    refine ⟨a*c,Nat.mul_pos ha hc,b*d,Nat.mul_pos hb hd,?_⟩
    push_cast
    linear_combination (d:ℝ)*h+(a:ℝ)*h'⟩

/-- Keeping one actual observation per rational clock preserves the
count up to the maximal number of pairs on any one clock. -/
theorem select_clock_dates {A : Type} (S : Finset A) (u : A→ℝ) (M : ℕ)
    (hcap : ∀ y∈S, 2*(S.filter (fun a => sameClock (u a) (u y))).card≤M) :
    ∃ F : Finset ℝ, F⊆S.image u ∧ (F:Set ℝ).Pairwise (fun x y => ¬sameClock x y) ∧
      2*S.card≤F.card*M := by
  classical
  let cl (a) := Quotient.mk clockSetoid (u a)
  let B := S.image cl
  have chooseHit (j) (hj : j∈B) : ∃ a∈S, cl a=j := mem_image.mp hj
  let rep (j) := if hj : j∈B then u (chooseHit j hj).choose else 0
  have spec (j) (hj : j∈B) : ∃ a∈S, rep j=u a ∧ cl a=j :=
    ⟨_,(chooseHit j hj).choose_spec.1,dif_pos hj,(chooseHit j hj).choose_spec.2⟩
  have key (j) (hj : j∈B) : Quotient.mk clockSetoid (rep j)=j := by
    obtain ⟨a,_,h,h'⟩ := spec j hj
    rw [h]; exact h'
  have inj : Set.InjOn rep (B:Set (Quotient clockSetoid)) := by
    intro j hj k hk h
    exact (key j hj).symm.trans ((congrArg (Quotient.mk clockSetoid) h).trans (key k hk))
  refine ⟨B.image rep,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,h,_⟩ := spec j hj
    exact mem_image.mpr ⟨a,ha,h.symm⟩
  · intro x hx y hy hne h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have he := @Quotient.sound ℝ clockSetoid (rep j) (rep k) h
    rw [key j hj,key k hk] at he
    exact hne (congrArg rep he)
  · rw [card_image_of_injOn inj,card_eq_sum_card_image cl S,Finset.mul_sum]
    calc
      _ ≤ ∑ _j∈B, M := by
        apply sum_le_sum
        intro j hj
        obtain ⟨a,ha,_,he⟩ := spec j hj
        apply (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans (hcap a ha)
        intro b hb
        obtain ⟨hb,hh⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hb,@Quotient.exact ℝ clockSetoid _ _ (hh.trans he.symm)⟩
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]

#print axioms select_clock_dates
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
