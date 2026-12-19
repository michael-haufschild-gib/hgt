import GaloisForLFunctions.HTGeometry.Distinctions.FewerAnswers

/-!
# The first possible cover has four readings

A group using only two answers on its pairs must omit
at least two readings. One can always make a cut across
these two answers and any one further pair. With at most
four readings the deficient family is therefore the
entire family and uses exactly three answers.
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

theorem Covers.uncut (h : Covers g P Q) (U : Set Z) :
    ∃ i, g (P i) ∈ U ↔ g (Q i) ∈ U := by
  obtain ⟨i,t|t⟩ := h.2 {x | g x ∈ U}
  · exact ⟨i,iff_of_false t.1 t.2⟩
  obtain ⟨x,m,_,p⟩ := t.1
  obtain ⟨y,l,_,r⟩ := t.2
  exact ⟨i,iff_of_true (p ▸ (show g x ∈ U from m)) (r ▸ (show g y ∈ U from l))⟩

variable [Fintype I] {S : Finset I}

theorem Covers.two_outside (h : Covers g P Q)
    (l : (S.biUnion (colours g P Q)).card = 2) :
    2 ≤ Sᶜ.card := by
  obtain ⟨a,b,n,k⟩ := Finset.card_eq_two.mp l
  have t (i) (p : i ∈ S) : colours g P Q i = {a,b} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_biUnion_of_mem _ p)
      (l.trans (h.1.size i).symm).le).trans k
  obtain ⟨i,p,q⟩ := h.omits a
  have oi : i ∈ Sᶜ := Finset.mem_compl.mpr fun w =>
    (colour.mp (show a ∈ colours g P Q i by rw [t i w]; exact Finset.mem_insert.mpr (.inl rfl))).elim
      p.symm q.symm
  have u : ∃ U : Set Z, a ∈ U ∧ b ∉ U ∧ ¬(g (P i) ∈ U ↔ g (Q i) ∈ U) := by
    by_cases m : g (P i) = b
    · have d : b ≠ g (Q i) := m ▸ h.1 i
      exact ⟨{a,g (Q i)},.inl rfl,fun r => r.elim n.symm d,fun e =>
        (e.mpr (.inr rfl)).elim p (h.1 i)⟩
    exact ⟨{a,g (P i)},.inl rfl,fun r => r.elim n.symm (Ne.symm m),fun e =>
      (e.mp (.inr rfl)).elim q (h.1 i).symm⟩
  obtain ⟨U,aU,bU,v⟩ := u
  obtain ⟨j,e⟩ := h.uncut U
  have oj : j ∈ Sᶜ := by
    apply Finset.mem_compl.mpr
    intro w
    have f {z} (r : z ∈ ({a,b} : Finset Z)) : z ∈ U ↔ g (Q j) ∈ U := by
      rw [← t j w] at r
      rcases colour.mp r with rfl|rfl
      · exact e
      rfl
    exact bU ((f (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr rfl)))).mpr
      ((f (Finset.mem_insert.mpr (.inl rfl))).mp aU))
  have ne : 1 < Sᶜ.card := lt_of_not_ge fun r => v
    ((Finset.card_le_one.mp r i oi j oj).symm ▸ e)
  exact ne

#print axioms Covers.uncut
#print axioms Covers.two_outside

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
