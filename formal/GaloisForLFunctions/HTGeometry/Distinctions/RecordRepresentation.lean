import GaloisForLFunctions.HTGeometry.Distinctions.RecordRigidity
import GaloisForLFunctions.HTGeometry.Distinctions.RecordCharts

/-!
# The extremal representation theorem for anonymous records

Starting data are a family of subsets and the empty reading. The
hypotheses are erasure tolerance, a capacity equality and minimum
propagation on one free record. They characterize the full families
of cuts. All nondegenerate sizes from three upwards occur.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

universe u v
variable {E : Type u} {X : Type v} {C : Set (Set E)}

theorem third_of_size [Finite X] (h : 3 ≤ Nat.card X) : Third X := by
  intro p q
  by_contra k
  have a : (Set.univ : Set X) ⊆ {p,q} := fun x _ =>
    Set.mem_insert_iff.mpr (or_iff_not_imp_left.mpr fun i => Set.mem_singleton_iff.mpr
      (by_contra fun j => k ⟨x,i,j⟩))
  have b := (Set.ncard_le_ncard a).trans (Set.ncard_insert_le p {q})
  rw [Set.ncard_univ,Set.ncard_singleton] at b
  exact (by decide : ¬3 ≤ 1 + 1) (h.trans b)

theorem Robust.many [Nonempty E] (r : Robust C) : Nontrivial (Place C) := by
  obtain ⟨x⟩ := ‹Nonempty E›
  obtain ⟨p,_,q,_,t⟩ := r.detects x
  exact ⟨p,q,t⟩

/-- Capacity and local minimum propagation are intrinsic tests. -/
def Optimal (C : Set (Set E)) : Prop :=
  ∅ ∈ C ∧ Saturated C ∧ ∃ p : Place C, Least p

variable [Finite E]

theorem Optimal.recover (o : Optimal C) : C = cuts o.2.1.slots :=
  o.2.1.rigid o.1 o.2.2.choose_spec

theorem Optimal.closed (o : Optimal C) {a b : Set E} (i : a ∈ C) (j : b ∈ C) :
    toggle a b ∈ C := (o.2.1.algebra o.2.2.choose).mp o.recover a i b j

theorem Optimal.every (o : Optimal C) (p : Place C) : Least p :=
  o.2.1.least_of_cuts o.recover p

theorem Optimal.reach (o : Optimal C) (p : Place C) {d : E} (u : d ∈ p.val) :
    (Records.reach p d).ncard = count C - 1 :=
  le_antisymm (o.every p d u) (o.2.1.reach_lower o.1 u)

theorem cut_optimal [Finite X] [Nontrivial X] (e : E ≃ Slot X) (m : Third X) :
    Optimal (cuts e) := by
  have s := cuts_saturated e m
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  let t := places e m p
  exact ⟨blank e,s,t,s.least_of_cuts ((s.algebra t).mpr fun _ i _ j => closed e i j) t⟩

/-- All nonempty finite extremizers, in both directions. -/
theorem representation [Nonempty E] :
    Optimal C ↔ ∃ X : Type u, Finite X ∧ Nontrivial X ∧ Third X ∧
      ∃ e : E ≃ Slot X, C = cuts e := by
  refine ⟨fun o => ⟨Place C,inferInstance,o.2.1.1.many,o.2.1.1.third,_,o.recover⟩,?_⟩
  rintro ⟨X,f,n,m,e,rfl⟩
  exact cut_optimal e m

/-- The stated budget is necessary as soon as the slot count
reaches the threshold. -/
theorem minimum_records [Nonempty E] (r : Robust C)
    (w : count C * (count C - 1) ≤ 2 * Nat.card E) :
    2 ^ (count C - 1) ≤ Nat.card C := by
  by_contra h
  have k := Nat.lt_of_not_ge h
  have b : Budget C := k.le
  have s : Saturated C := ⟨r,b,le_antisymm (capacity r b) w⟩
  letI := r.many
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place C))
  exact h (by rw [← s.size p]; exact free_capacity p)

theorem sharp (k : ℕ) (w : 3 ≤ k) :
    ∃ C : Set (Set (Slot (Fin k))), Optimal C ∧ count C = k ∧
      Nat.card C = 2 ^ (k - 1) ∧ 2 * Nat.card (Slot (Fin k)) = k * (k - 1) := by
  let m : Third (Fin k) := third_of_size (by rw [Nat.card_fin]; exact w)
  let p : Fin k := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) w⟩
  obtain ⟨q,n,_⟩ := m p p
  letI : Nontrivial (Fin k) := ⟨q,p,n⟩
  let e := Equiv.refl (Slot (Fin k))
  have t := cut_optimal e m
  have g := ((cut_chart e).count_eq m).trans (Nat.card_fin k)
  exact ⟨_,t,g,(cuts_count e).trans (by rw [Nat.card_fin]),by rw [t.2.1.2.2,g]⟩

omit [Finite E] in
/-- With no slots, the blank is the only possible record in a table
containing the blank and no place can be free. -/
theorem degenerate [IsEmpty E] (z : ∅ ∈ C) : C = {∅} ∧ ¬Optimal C := by
  constructor
  · ext a
    have r : a = ∅ := Set.ext fun x => isEmptyElim x
    rw [r]
    exact iff_of_true z rfl
  rintro ⟨_,_,p,_⟩
  obtain ⟨x,_⟩ := p.property.2.1
  exact isEmptyElim x

#print axioms Optimal.recover
#print axioms Optimal.closed
#print axioms Optimal.every
#print axioms Optimal.reach
#print axioms cut_optimal
#print axioms representation
#print axioms minimum_records
#print axioms sharp
#print axioms degenerate

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
