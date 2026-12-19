import GaloisForLFunctions.HTGeometry.Distinctions.Origins

/-!
# The duality forced by loss of an answer

Identify a silent or minimal experiment with the unnamed cut that
records its least changes. The two additions are pointwise disagreement
on the incidence relation between experiments and finite changes.
Both arguments of this pairing are separated.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

def response (p : Bit I) := largest p.obs

theorem least_response (p : Bit I) : least (response p) = edges p.obs :=
  least_largest _

theorem at_cut (S : Set I) : response (Bit.cut S) = singleTest S := by
  change evenFinite I \ span (questionOf S) = _
  rw [span_eq_orth]; rfl

theorem response_injective : Function.Injective (response (I := I)) := by
  intro p q e
  have t := congrArg least e
  rw [least_response,least_response] at t
  apply Bit.ext
  intro i j
  rw [edges_injective t]

theorem response_zero : response (0 : Bit I) = ∅ := by
  rw [← Bit.zero_cut,at_cut]
  ext D
  rw [singleTest_iff,Set.empty_inter,Set.ncard_empty]
  exact iff_of_false (fun u => u.2 ⟨0,rfl⟩) (fun t => t.elim)

theorem response_even (p : Bit I) : response p ⊆ evenFinite I := Set.sdiff_subset

theorem at_pair (p : Bit I) (i j : I) :
    toggle {i} {j} ∈ response p ↔ ¬p.obs i j := by
  obtain ⟨S,rfl⟩ := p.covers
  rw [at_cut]
  have w : toggle {i} {j} ∈ evenFinite I := ((orth_pair Set.univ i j).mpr rfl).1
  exact (and_iff_right w).trans (not_congr (orth_pair S i j))

theorem catalog_response (h : Completes C) (a : C.Nonempty) (p : Bit I) :
    response p ∈ Catalog C := of_legal h a (span_legal _)

theorem response_nonempty : (response p).Nonempty ↔ p ≠ 0 :=
  Set.nonempty_iff_ne_empty.trans (by rw [← response_zero]; exact not_congr response_injective.eq_iff)

theorem minimal_response (h : Completes C) (a : C.Nonempty) (p : Bit I) :
    Irreducible C (response p) ↔ p ≠ 0 := by
  rw [← response_nonempty]
  refine ⟨fun v => v.2.1,?_⟩
  obtain ⟨S,rfl⟩ := p.covers
  rw [at_cut,singleTest_first]
  exact first_minimal h a

theorem recover_question (h : Completes C) (a : C.Nonempty) :
    M = ∅ ∨ Irreducible C M ↔ ∃! p : Bit I, response p = M := by
  constructor
  · intro v
    have exists_reading : ∃ p : Bit I, response p = M := by
      rcases v with rfl|d
      · exact ⟨0,response_zero⟩
      obtain ⟨S,_,rfl⟩ := (irreducible_iff h a).mp d
      exact ⟨_,at_cut S⟩
    obtain ⟨p,t⟩ := exists_reading
    exact ⟨p,t,fun _ k => response_injective (k.trans t.symm)⟩
  rintro ⟨p,rfl,_⟩
  by_cases k : p = 0
  · exact .inl (k.symm ▸ response_zero)
  exact .inr ((minimal_response h a p).mpr k)

theorem response_add (p q : Bit I) :
    response (p+q) = toggle (response p) (response q) := by
  obtain ⟨S,rfl⟩ := p.covers
  obtain ⟨T,rfl⟩ := q.covers
  ext D
  rw [Bit.add_cut,at_cut,mem_toggle,at_cut,at_cut,singleTest_iff,singleTest_iff,singleTest_iff]
  by_cases d : D ∈ evenFinite I
  · rw [Set.inter_comm _ D,inter_toggle,toggle_even (d.1.inter_of_left _) (d.1.inter_of_left _),
      Set.inter_comm D S,Set.inter_comm D T]
    tauto
  tauto

theorem response_change (p : Bit I) (d : D ∈ evenFinite I) (e : E ∈ evenFinite I) :
    toggle D E ∈ response p ↔ ¬(D ∈ response p ↔ E ∈ response p) := by
  obtain ⟨S,rfl⟩ := p.covers
  rw [at_cut,singleTest_iff,singleTest_iff,singleTest_iff,inter_toggle,
    toggle_even (d.1.subset Set.inter_subset_right) (e.1.subset Set.inter_subset_right)]
  have t := (evenLinear I).2 d e
  tauto

theorem at_singleton (d : D ∈ evenFinite I) (i : I) :
    D ∈ response (Bit.cut {i}) ↔ i ∈ D := by
  rw [at_cut,singleTest_iff,Set.inter_comm,Maps.singleton_even,and_iff_right d,not_not]

theorem separate_changes (d : D ∈ evenFinite I) (e : E ∈ evenFinite I) :
    D = E ↔ ∀ p : Bit I, D ∈ response p ↔ E ∈ response p :=
  ⟨by rintro rfl _; exact Iff.rfl,fun w =>
    Set.ext fun i => (at_singleton d i).symm.trans ((w _).trans (at_singleton e i))⟩

#print axioms least_response
#print axioms response_injective
#print axioms at_pair
#print axioms minimal_response
#print axioms recover_question
#print axioms response_add
#print axioms response_change
#print axioms at_singleton
#print axioms separate_changes

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
