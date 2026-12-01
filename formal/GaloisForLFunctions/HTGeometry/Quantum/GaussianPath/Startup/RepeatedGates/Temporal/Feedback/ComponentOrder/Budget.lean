import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Ranks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Incidence charges for discarded receivers -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
variable {J V : Type*} [DecidableEq V]

/-- Each gate consumes at most two incidences from a family of
distinct receiver wires. -/
theorem degree_sum (w : List (V×V)) (F : Finset J) (y : J → V) (hy : Set.InjOn y F) :
    ∑ i∈F, degree w (y i)≤2*w.length := by
  classical
  induction w with
  | nil => simp [degree]
  | cons e w ih =>
    let T := F.filter fun i => touched e (y i)
    have hcount : T.card≤2 := calc
      _ ≤ ({e.1,e.2}:Finset V).card := card_le_card_of_injOn y
        (fun i hi => by
          change y i∈({e.1,e.2}:Finset V)
          simpa only [mem_insert,mem_singleton,touched] using (mem_filter.mp hi).2)
        (hy.mono (filter_subset ..))
      _ ≤ _ := by simpa only [card_singleton] using (card_insert_le e.1 {e.2})
    simp only [degree,sum_add_distrib,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [←card_filter]
    exact Nat.add_le_add ih hcount

/-- A disjoint packet meeting marked wires can be charged to its own
marked representative. -/
theorem unmarked_count [Fintype J] (w : List (V×V)) (S : J → Finset V)
    (hd : ∀ i j, i≠j → Disjoint (S i) (S j)) :
    let F := univ.filter fun i => Disjoint (S i) (marked w)
    Fintype.card J≤2*redundant w+F.card := by
  classical
  intro F
  let A := (univ : Finset J) \ F
  have pick (i : A) : ∃ z : marked w, (z:V)∈S i := by
    have he := (mem_sdiff.mp i.2).2
    have hn : ¬Disjoint (S i) (marked w) := fun hh => he (mem_filter.mpr ⟨mem_univ _,hh⟩)
    obtain ⟨z,hz,hm⟩ := not_disjoint_iff.mp hn
    exact ⟨⟨z,hm⟩,hz⟩
  choose get hget using pick
  have hi : Function.Injective get := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hd i j hn) (hget i) (he.symm ▸ hget j)
  have hcard := card_le_card_of_injective hi
  have he := card_sdiff_add_card_eq_card (subset_univ F)
  have hm := marked_le_twice_redundant w
  change A.card≤(marked w).card at hcard
  change A.card+F.card=(univ:Finset J).card at he
  rw [card_univ] at he
  omega

/-- High-degree receivers can occupy at most the total incidence budget
divided by the prescribed cutoff. -/
theorem low_degree_count (w : List (V×V)) (F : Finset J) (y : J → V) (hy : Set.InjOn y F) (B : ℕ) :
    let G := F.filter fun i => degree w (y i)≤B
    B*F.card≤2*w.length+B*G.card := by
  classical
  intro G
  let T := F \ G
  have hsub : T⊆F := sdiff_subset
  have hdeg : ∀ i∈T, B≤degree w (y i) := by
    intro i hi
    exact (lt_of_not_ge fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hsub hi,hh⟩)).le
  have hcost : B*T.card≤2*w.length := calc
    _ = ∑ _i∈T, B := by simp [Nat.mul_comm]
    _ ≤ ∑ i∈T, degree w (y i) := sum_le_sum hdeg
    _ ≤ _ := degree_sum w T y (hy.mono hsub)
  have he : T.card+G.card=F.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [←he,Nat.mul_add]
  exact Nat.add_le_add_right hcost _

#print axioms low_degree_count
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
