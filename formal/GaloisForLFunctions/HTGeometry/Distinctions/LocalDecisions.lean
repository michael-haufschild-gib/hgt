import GaloisForLFunctions.HTGeometry.Distinctions.Normalization

/-!
# Local decisions in an arbitrary Boolean algebra

A region becomes freely replaceable after normalization
precisely when every positive free region contains a positive
free subregion deciding it. Least free bounds and arbitrary
joins are not needed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

def Decides (D : Set B) (r : B) :=
  ∀ p, Free D p → p ≠ ⊥ → ∃ q, Free D q ∧ q ≠ ⊥ ∧ q ≤ p ∧ (q ≤ r ∨ q ≤ rᶜ)

def Invisible (D : Set B) (r : B) :=
  ∀ p, Free D p → p ≠ ⊥ → ¬ p ≤ r

theorem hidden : Invisible D x ↔ xᶜ ∈ normalize D := by
  have a (p : B) : Disjoint xᶜ p ↔ p ≤ x := by
    rw [← le_compl_iff_disjoint_left,compl_compl]
  change _ ↔ Hits D xᶜ
  simp only [Hits,Invisible,a]

theorem invisible_down (h : Invisible D x) (l : y ≤ x) : Invisible D y :=
  fun _ t n k => h _ t n (k.trans l)

theorem mixed (p r : B) : patch r (p ⊓ r)ᶜ (p ⊓ rᶜ)ᶜ = pᶜ := by
  rw [compl_inf,compl_inf,compl_compl,sup_comm pᶜ,sup_comm pᶜ,patch_mem]

theorem necessary (t : Free (normalize D) r) : Decides D r := by
  intro p k n
  by_contra h
  have a : Invisible D (p ⊓ r) := fun q u m l =>
    h ⟨_,u,m,l.trans inf_le_left,.inl (l.trans inf_le_right)⟩
  have b : Invisible D (p ⊓ rᶜ) := fun q u m l =>
    h ⟨_,u,m,l.trans inf_le_left,.inr (l.trans inf_le_right)⟩
  have s := t _ (hidden.mp a) _ (hidden.mp b)
  rw [mixed,← hidden] at s
  exact s _ k n le_rfl

theorem sufficient (t : Decides D r) : Free (normalize D) r := by
  intro a l b g p k n d
  obtain ⟨q,u,m,i,j⟩ := t _ k n
  rcases j with f|f
  · apply l _ u m
    exact disjoint_iff_inf_le.mpr ((le_inf
      (le_sup_of_le_left (le_inf inf_le_left (inf_le_right.trans f))) (inf_le_right.trans i)).trans
      d.le_bot)
  apply g _ u m
  exact disjoint_iff_inf_le.mpr ((le_inf
    (le_sup_of_le_right (le_inf inf_le_left (inf_le_right.trans f))) (inf_le_right.trans i)).trans
    d.le_bot)

theorem decision : Free (normalize D) r ↔ Decides D r :=
  ⟨necessary,sufficient⟩

theorem grows (k : Free D r) : Free (normalize D) r := by
  apply sufficient
  intro p h n
  by_cases f : p ≤ r
  · exact ⟨_,h,n,le_rfl,.inl f⟩
  exact ⟨_,h.meet k.neg,mt without.mpr f,inf_le_left,.inr inf_le_right⟩

theorem contracts (D : Set B) : normalize (normalize D) ⊆ normalize D :=
  fun _ h r l => h r (grows l)

theorem hereditary (h : Free (normalize D) x) (n : Invisible D x) (a : y ≤ x) :
    Free (normalize D) y := by
  apply sufficient
  intro p i j
  obtain ⟨q,t,m,l,k⟩ := necessary h _ i j
  exact ⟨_,t,m,l,.inr ((k.resolve_left (n _ t m)).trans (compl_le_compl a))⟩

#print axioms hidden
#print axioms mixed
#print axioms decision
#print axioms grows
#print axioms contracts
#print axioms hereditary

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
