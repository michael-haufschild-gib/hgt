import GaloisForLFunctions.HTGeometry.Distinctions.WhenTheTwoTestsAgree

/-!
# Embedding two lists of answers

With enough yes and no positions a recorded row can be
rearranged to match prescribed answers on a finite set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

variable {b c n : ℕ}

theorem Symmetric.fit [Nonempty Q] (h : Symmetric a) (t : Pattern a U) (k : W.Finite)
    (p : (W ∩ V).encard ≤ U.encard) (r : (W ∩ Vᶜ).encard ≤ Uᶜ.encard) :
    ∃ T, Pattern a T ∧ ∀ i ∈ W, i ∈ T ↔ i ∈ V := by
  obtain ⟨f,b,l⟩ := (k.inter_of_left V).exists_injOn_of_encard_le p
  obtain ⟨g,c,m⟩ := (k.inter_of_left Vᶜ).exists_injOn_of_encard_le r
  let s (i : Q) := if i ∈ V then f i else g i
  have q (i) (u : i ∈ W) : s i ∈ U ↔ i ∈ V := by
    by_cases j : i ∈ V
    · rw [show s i = f i from if_pos j]
      exact iff_of_true (b ⟨u,j⟩) j
    rw [show s i = g i from if_neg j]
    exact iff_of_false (c ⟨u,j⟩) j
  have inj : Set.InjOn s W := by
    intro i y j z e
    have a₀ := q i y
    rw [e] at a₀
    have d := a₀.symm.trans (q j z)
    by_cases o : i ∈ V
    · have v := d.mp o
      rw [show s i = f i from if_pos o,show s j = f j from if_pos v] at e
      exact l ⟨y,o⟩ ⟨z,v⟩ e
    have v := mt d.mpr o
    rw [show s i = g i from if_neg o,show s j = g j from if_neg v] at e
    exact m ⟨y,o⟩ ⟨z,v⟩ e
  obtain ⟨w,d,_,e⟩ := h.approximate k inj
  exact ⟨_,d _ t,fun i y => by rw [Set.mem_preimage,e _ y]; exact q i y⟩

theorem Symmetric.restrict [Nonempty Q] (h : Symmetric a) (l : ClosedPatterns a)
    (t : Pattern a U) (p : V.encard ≤ U.encard) (r : Vᶜ.encard ≤ Uᶜ.encard) : Pattern a V :=
  l V fun _ k => h.fit t k ((Set.encard_le_encard Set.inter_subset_right).trans p)
    ((Set.encard_le_encard Set.inter_subset_right).trans r)

theorem Symmetric.bounded [Nonempty Q] (h : Symmetric a) (l : ClosedPatterns a)
    (z : ¬ Function.Surjective (row a)) :
    ∃ n : ℕ, ∀ U, Pattern a U → U.encard < ↑n ∨ Uᶜ.encard < ↑n := by
  by_contra! k
  apply z
  intro V
  apply l
  intro W m
  obtain ⟨U,t,p,r⟩ := k W.ncard
  rw [m.cast_ncard_eq] at p r
  exact h.fit t m ((Set.encard_le_encard Set.inter_subset_left).trans p)
    ((Set.encard_le_encard Set.inter_subset_left).trans r)

#print axioms Symmetric.fit
#print axioms Symmetric.restrict
#print axioms Symmetric.bounded

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
