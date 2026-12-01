import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Certificates
import Mathlib.Data.Fintype.EquivFin

/-! # Ordered sources and receivers in unmarked triples -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
noncomputable section
variable {V : Type*} [DecidableEq V]

private def together (w : List (V×V)) (S : Finset V) :=
  ∀ x∈S, ∀ y∈S, label w x=label w y

private theorem two_distinct {S : Finset V} (hS : 2<S.card) :
    ∃ x∈S, ∃ y∈S, x≠y := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
  by_contra! hh
  have hs : S⊆{x} := fun y hy => mem_singleton.mpr (hh y hy x hx)
  have hc := card_le_card hs
  rw [card_singleton] at hc
  omega

private theorem older {e : V×V} {w : List (V×V)} {y : V} (h : y∉marked (e::w)) : y∉marked w := by
  intro hy
  by_cases he : label w e.1=label w e.2
  · exact h (by rw [marked,if_pos he]; exact mem_insert_of_mem (mem_insert_of_mem hy))
  · exact h (by rwa [marked,if_neg he])

private theorem same_component_pair (S : Finset V) (hS : 2<S.card) (w : List (V×V))
    (hm : ∀ y∈S, y∉marked w) (hs : together w S) :
    ∃ x∈S, ∃ y∈S, certified w x y := by
  induction w with
  | nil =>
    obtain ⟨x,hx,y,hy,hn⟩ := two_distinct hS
    exact (hn (hs x hx y hy)).elim
  | cons e w ih =>
    by_cases prev : together w S
    · obtain ⟨x,hx,y,hy,hcert⟩ := ih (fun i hi => older (hm i hi)) prev
      refine ⟨x,hx,y,hy,?_⟩
      by_cases ht : touched e y
      · have hn : ¬Nonmerging e w := by
          intro he
          have hmark := hm y hy
          rw [marked,if_pos (show label w e.1=label w e.2 from he)] at hmark
          rcases ht with rfl|rfl
          · exact hmark (mem_insert_self ..)
          · exact hmark (mem_insert_of_mem (mem_insert_self ..))
        exact touched_certificate e w (prev x hx y hy) ht hn hcert
      · exact untouched_certificate e w (prev x hx y hy) ht hcert
    · have hy : ∃ y∈S, ¬touched e y := by
        by_contra! h
        have hh : S⊆{e.1,e.2} := fun i hi => by simpa only [mem_insert,mem_singleton,touched] using h i hi
        have hc := (card_le_card hh).trans (card_insert_le ..)
        rw [card_singleton] at hc
        omega
      obtain ⟨y,hy,ht⟩ := hy
      have hx : ∃ x∈S, label w x≠label w y := by
        by_contra! he
        exact prev (fun a ha b hb => (he a ha).trans (he b hb).symm)
      obtain ⟨x,hx,he⟩ := hx
      exact ⟨x,hx,y,hy,birth_certificate e w (hs x hx y hy) he ht⟩

/-- Primary rank orders distinct final components. Each merger bit
refines that order on its component without changing the primary rank. -/
def sourceRank [Fintype V] (w : List (V×V)) (b : ℕ → Bool) (v : V) :=
  ((Fintype.equivFin V) (label w v)).val*2^w.length+rank b w v

private theorem earlier_component [Fintype V] (w : List (V×V)) (b : ℕ → Bool) {x z : V}
    (h : (Fintype.equivFin V) (label w z)<(Fintype.equivFin V) (label w x)) :
    sourceRank w b z<sourceRank w b x := by
  let f (v : V) := ((Fintype.equivFin V) (label w v)).val
  have hl : f z+1≤f x := h
  have hh := Nat.mul_le_mul_right (2^w.length) hl
  change f z*2^w.length+rank b w z<f x*2^w.length+rank b w x
  rw [Nat.add_mul,Nat.one_mul] at hh
  have hz := rank_lt b w z
  omega

/-- Each unmarked packet furnishes a pair whose required order is
forced by at most one bit per receiver call plus one initial bit. -/
theorem packet_certificate [Fintype V] (w : List (V×V)) (S : Finset V) (hS : 2<S.card)
    (hm : ∀ y∈S, y∉marked w) :
    ∃ x∈S, ∃ y∈S, Forces w.length (degree w y+1)
      (fun b => ∀ z∈inputs w y, sourceRank w b z<sourceRank w b x) := by
  classical
  by_cases hs : together w S
  · obtain ⟨x,hx,y,hy,F,hF,a,hk,hb⟩ := same_component_pair S hS w hm hs
    refine ⟨x,hx,y,hy,F,hF,a,hk,fun b hh z hz => ?_⟩
    simp only [sourceRank,label_of_input w hz,hs x hx y hy,Nat.add_lt_add_iff_left]
    exact hb b hh z hz
  · have hx : ∃ x∈S, ∃ y∈S, (Fintype.equivFin V) (label w y)<(Fintype.equivFin V) (label w x) := by
      by_contra! he
      exact hs (fun i hi j hj => (Fintype.equivFin V).injective ((he i hi j hj).antisymm (he j hj i hi)))
    obtain ⟨x,hx,y,hy,he⟩ := hx
    exact ⟨x,hx,y,hy,∅,empty_subset _,fun _ => false,by simp,fun b _ z hz =>
      earlier_component w b (by rwa [label_of_input w hz])⟩

#print axioms packet_certificate
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
