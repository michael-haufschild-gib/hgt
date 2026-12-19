import GaloisForLFunctions.HTGeometry.Distinctions.Experiments
import GaloisForLFunctions.HTGeometry.Distinctions.RecordGeometry

/-!
# Least changes of an arbitrary diagnostic

We remember only inclusion-minimal changes witnessed by a property
of reports. Every such family on a one-erasure model consists
exactly of the two-place changes crossing one uniquely determined
partition. The diagnostic itself can be completely nonlinear.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

def least (M : Set (Set I)) := {D ∈ M | ∀ E ∈ M, E ⊆ D → E = D}

def edges (r : Setoid I) := supports (Quotient.mk r)

theorem edge {r : Setoid I} {i j : I} : {i,j} ∈ edges r ↔ ¬r i j :=
  (support_pair _ _).trans (not_congr Quotient.eq)

theorem edges_iff {r : Setoid I} : D ∈ edges r ↔ ∃ i j, ¬r i j ∧ D = {i,j} := by
  change Elementary (Quotient.mk r) D ↔ _
  simp only [elementary_iff,Ne,Quotient.eq]

theorem edges_le {r s : Setoid I} : edges r ⊆ edges s ↔ s ≤ r := by
  constructor
  · intro h
    exact Setoid.le_def.mpr fun {_ _} v => by_contra fun n => edge.mp (h (edge.mpr n)) v
  intro h D d
  obtain ⟨i,j,n,rfl⟩ := edges_iff.mp d
  exact edge.mpr fun k => n (h k)

theorem edges_injective : Function.Injective (edges (I := I)) :=
  fun _ _ h => le_antisymm (edges_le.mp h.ge) (edges_le.mp h.le)

theorem edges_nonempty {r : Setoid I} : (edges r).Nonempty ↔ r ≠ ⊤ := by
  rw [visible]
  constructor
  · rintro ⟨D,d⟩
    obtain ⟨i,j,n,_⟩ := edges_iff.mp d
    exact ⟨i,j,n⟩
  rintro ⟨_,_,n⟩
  exact ⟨_,edge.mpr n⟩

/-- The two readings have the same effect modulo undetectable changes. -/
abbrev partition (K : Set (Set I)) := Setoid.ker (fun i : I => test {i} K)

theorem partition_iff (k : Linear K) (i j : I) :
    partition K i j ↔ toggle {i} {j} ∈ K := by
  change test {i} K = test {j} K ↔ _
  constructor
  · intro t
    have a : {i} ∈ test {i} K := by
      change toggle {i} {i} ∈ K
      rw [toggle_same]
      exact k.1
    exact show {i} ∈ test {j} K from t ▸ a
  intro w
  ext D
  change toggle D {i} ∈ K ↔ toggle D {j} ∈ K
  rw [← k.shift w (toggle D {i}),toggle_commute {i} {j},toggle_commute D {i},
    join_diff,toggle_commute {j} D]

theorem internal (k : Linear K) (d : D ∈ evenFinite I)
    (t : Maps.Together (partition K) D) : D ∈ K := by
  refine even_induction (fun S => Maps.Together (partition K) S → S ∈ K)
    (fun _ => k.1) ?_ d t
  intro i j S n a b _ ih h
  have r := (partition_iff k i j).mp (h _ (.inl rfl) _ (.inr (.inl rfl)))
  rw [Maps.singleton_sum n] at r
  rw [join_two n a b]
  exact k.2 r (ih fun _ u _ v => h _ (.inr (.inr u)) _ (.inr (.inr v)))

theorem crosses (k : Linear K) (d : D ∈ evenFinite I \ K) :
    ∃ E ∈ edges (partition K), E ⊆ D := by
  by_contra g
  exact d.2 (internal k d.1 fun i a j b => by_contra fun n =>
    g ⟨_,edge.mpr n,Set.pair_subset_iff.mpr ⟨a,b⟩⟩)

theorem edge_visible (k : Linear K) (d : D ∈ edges (partition K)) :
    D ∈ evenFinite I \ K := by
  obtain ⟨i,j,n,rfl⟩ := edges_iff.mp d
  have w : i ≠ j := by rintro rfl; exact n ((partition _).refl _)
  exact ⟨pair_even w,fun p => n ((partition_iff k i j).mpr (by rw [Maps.singleton_sum w]; exact p))⟩

theorem least_eq (k : Linear K) :
    least (evenFinite I \ K) = edges (partition K) := by
  ext D
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨E,p,l⟩ := crosses k d
    exact w E (edge_visible k p) l ▸ p
  intro t
  refine ⟨edge_visible k t,?_⟩
  obtain ⟨i,j,_,rfl⟩ := edges_iff.mp t
  intro E e l
  exact least_even e.1 (Set.nonempty_iff_ne_empty.mpr (fun a => e.2 (a.symm ▸ k.1))) l

theorem least_separates (h : Completes C) (a : C.Nonempty) (P : Set (Set I)) :
    least (seen C P) = edges (partition (periods C P)) := by
  rw [(homogeneous h a).seen_eq,h.motions_eq,least_eq (period_linear _ _)]

#print axioms edges_le
#print axioms edges_injective
#print axioms partition_iff
#print axioms internal
#print axioms crosses
#print axioms least_eq
#print axioms least_separates

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
