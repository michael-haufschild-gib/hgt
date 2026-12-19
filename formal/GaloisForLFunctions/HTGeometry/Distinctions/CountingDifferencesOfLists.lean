import GaloisForLFunctions.HTGeometry.Distinctions.DifferencesOfLists

/-!
# An exact sum over differences

Group pairs by their difference. The remaining sum counts all ways
to restore the cancelled common entries.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Lists

open Finset Gap

variable {X R : Type*} [Fintype X] [DecidableEq X] {m n r d : ℕ}
  {p q u : X → ℕ} {z : X → ℤ} {P : (X → ℤ) → Prop}

/-- Sum any contribution over pairs with a selected difference. -/
def pairs [AddCommMonoid R] (m : ℕ) (P : (X → ℤ) → Prop) (f : (X → ℕ) → (X → ℕ) → R) :=
  ∑ p ∈ Hist X m, ∑ q ∈ Hist X m, if P (diff p q) then f p q else 0

variable [AddCommMonoid R]

/-- Each feasible difference has an ordinary histogram as its remaining parameter. -/
def copies (m : ℕ) (z : X → ℤ) (f : (X → ℕ) → (X → ℕ) → R) :=
  ∑ u ∈ Hist X (m-height z), f (gain z + u) (loss z + u)

theorem by_difference (m : ℕ) (P : (X → ℤ) → Prop) (f : (X → ℕ) → (X → ℕ) → R) :
    pairs m P f = ∑ z ∈ visible m P, copies m z f := by
  let s := ((Hist X m) ×ˢ (Hist X m)).filter fun r => P (diff r.1 r.2)
  have e : pairs m P f = ∑ v ∈ s, f v.1 v.2 := by
    unfold pairs s
    rw [sum_filter,sum_product]
  have l : ∀ v ∈ s, diff v.1 v.2 ∈ visible m P := by
    intro v b
    obtain ⟨a,c⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_image.mpr ⟨v,a,rfl⟩,c⟩
  rw [e,← sum_fiberwise_of_maps_to l (fun r => f r.1 r.2)]
  apply sum_congr rfl
  intro z t
  obtain ⟨a,h,u⟩ := actual t
  unfold copies
  symm
  refine sum_bij' (fun v _ => (gain z + v,loss z + v)) (fun r _ => shared r.1 r.2)
    ?_ ?_ (fun v _ => (after_padding _ _).2) ?_ (fun _ _ => rfl)
  · intro v k
    have r := (after_padding z v).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (padded h u k),r.symm ▸ a⟩,r⟩
  · rintro ⟨p,q⟩ b
    obtain ⟨v,g⟩ := mem_filter.mp b
    have r := height_decomposition (mem_product.mp (mem_filter.mp v).1).1 q
    rw [entries,← g]
    exact Nat.eq_sub_of_add_eq' r
  rintro ⟨p,q⟩ b
  have g : diff p q = z := (mem_filter.mp b).2
  subst z
  exact Prod.ext (cancel p q).1 (cancel p q).2

theorem empty_copies (h : height z = m) (f : (X → ℕ) → (X → ℕ) → R) :
    copies m z f = f (gain z) (loss z) := by
  have g : (0 : X → ℕ) ∈ Hist X 0 := entries.mpr (by simp)
  rw [copies,h,Nat.sub_self,sum_eq_single_of_mem _ g,add_zero,add_zero]
  intro u k n
  exact (n (funext fun i => Nat.eq_zero_of_le_zero
    ((single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (entries.mp k)))).elim

#print axioms by_difference
#print axioms empty_copies

end Contrast.Lists

end GaloisForLFunctions.HTGeometry.Distinctions
