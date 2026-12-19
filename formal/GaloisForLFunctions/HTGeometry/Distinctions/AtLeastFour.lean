import GaloisForLFunctions.HTGeometry.Distinctions.EveryCut

/-!
# Sharp restrictions on the number of readings

Distinct representatives fail somewhere. In a family of
at most four readings this determines the entire set of
answers at the selected confusions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

variable {P Q : I → X}

theorem Covers.small [Fintype I] (h : Covers g P Q) (l : Fintype.card I ≤ 4) :
    Fintype.card I = 4 ∧ (Finset.univ.biUnion (colours g P Q)).card = 3 := by
  obtain ⟨S,p⟩ := h.deficient
  have c := Finset.card_le_univ S
  have m : 2 ≤ (S.biUnion (colours g P Q)).card := by
    obtain ⟨i,t⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) p)
    exact (h.1.size i).ge.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem _ t))
  have n : (S.biUnion (colours g P Q)).card ≠ 2 := by
    intro v
    have b := h.two_outside v
    rw [Finset.card_compl] at b
    omega
  have e : S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ]
    omega
  rw [← e]
  exact ⟨by omega,by omega⟩

theorem Covers.four (h : Covers g P Q) : AtLeast 4 I := by
  rcases finite_or_infinite I with t|t
  · letI := Fintype.ofFinite I
    apply AtLeast.finite.mpr
    exact le_of_not_gt fun k => k.ne (h.small k.le).1
  exact AtLeast.infinite

theorem minimum_two (h : Occurs 2 g I) : AtLeast 4 I ∧ ThreeTwins g := by
  obtain ⟨P,Q,t⟩ := cover_criterion.mp h
  exact ⟨t.four,t.three_twins⟩

#print axioms Covers.small
#print axioms Covers.four
#print axioms minimum_two

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
