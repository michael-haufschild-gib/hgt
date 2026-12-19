import GaloisForLFunctions.HTGeometry.Distinctions.FiniteMotions
import GaloisForLFunctions.HTGeometry.Distinctions.EvidenceExchange

/-!
# Exchangeability as transitivity of finite motions

There is a criterion using no preassigned changes, pairs or matching
data. In the determined case, the free records form a single orbit
of finite motions exactly when every minimal information loss admits
a free reversal.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

variable {X E : Type*} {C : Set (Set E)} {D : Set (Setoid X)}

def Reachable (D : Set (Setoid X)) (x y : X) :=
  ∃ e : Equiv.Perm X, Finitary e ∧ Respects D e ∧ e x = y

def Transitive (D : Set (Setoid X)) := ∀ x y, Reachable D x y

theorem finitary_swap (x y : X) : Finitary (Equiv.swap x y) :=
  ((Set.finite_singleton y).insert x).subset fun _ h =>
    or_iff_not_imp_left.mpr fun u => by_contra fun v => h (Equiv.swap_apply_of_ne_of_ne u v)

theorem swap_cells (r : Setoid X) (x y : X) :
    (∀ i, r i (Equiv.swap x y i)) ↔ r x y := by
  refine ⟨fun h => by simpa only [Equiv.swap_apply_left] using h x,fun h i => ?_⟩
  by_cases n : i = x
  · rw [n,Equiv.swap_apply_left]; exact h
  by_cases m : i = y
  · rw [m,Equiv.swap_apply_right]; exact r.symm h
  rw [Equiv.swap_apply_of_ne_of_ne n m]

namespace Exact

variable [Nonempty X] (h : Exact D)
include h

theorem swap (x y : X) :
    Respects D (Equiv.swap x y) ↔ residual (branching D) x y :=
  (h.finite_motion (finitary_swap x y)).trans (swap_cells _ x y)

theorem orbit (x y : X) : Reachable D x y ↔ residual (branching D) x y := by
  constructor
  · rintro ⟨e,u,v,rfl⟩
    exact (h.finite_motion u).mp v x
  exact fun k => ⟨_,finitary_swap x y,(h.swap _ _).mpr k,Equiv.swap_apply_left _ _⟩

theorem single_orbit : Transitive D ↔ D = binary X := by
  constructor
  · intro t
    apply h.1.exact
    intro s i
    by_contra g
    have m : s = ⊤ := silent_iff_top.mpr fun x y =>
      residual_iff.mp ((h.orbit _ _).mp (t x y)) s ⟨i,g⟩
    exact g (top_or_coatom.mp (.inl m))
  intro k x y
  refine (h.orbit _ _).mpr (residual_iff.mpr ?_)
  rintro s ⟨i,j⟩
  exact (j (show s ∈ binary X from k ▸ i)).elim

theorem anonymous : Transitive D ↔ ∀ e : Equiv.Perm X, Respects D e := by
  refine ⟨fun t e => ?_,fun k x y => ⟨_,finitary_swap _ _,k _,Equiv.swap_apply_left _ _⟩⟩
  rw [h.single_orbit.mp t]
  exact narrow_pre e

end Exact

def system (h : Positive C) := experiments h.slots C

theorem exact_system (h : Positive C) (g : Determined C) : Exact (system h) :=
  ⟨full h,(determined_iff h).mp g⟩

theorem exchange_orbit (h : Positive C) (g : Determined C) :
    Exchangeable C ↔ Transitive (system h) := by
  letI := h.many
  have i := exact_system h g
  rw [h.exchangeable,negative_iff h,i.single_orbit]
  exact ⟨i.1.exact,fun k => k.le⟩

theorem forced_motion (h : Positive C) (g : Determined C) :
    (∀ a ∈ C, ∀ b ∈ C, toggle a b ∈ C) ↔ Transitive (system h) :=
  h.reversal_algebra.symm.trans (exchange_orbit h g)

theorem recognizes_by_symmetry (h : Positive C) :
    Negative C ↔ Determined C ∧ Transitive (system h) :=
  ⟨fun n => ⟨determines h n,(exchange_orbit h (determines h n)).mp
    (h.exchangeable.mpr n)⟩,fun k => h.exchangeable.mp ((exchange_orbit h k.1).mpr k.2)⟩

#print axioms Exact.swap
#print axioms Exact.orbit
#print axioms Exact.single_orbit
#print axioms Exact.anonymous
#print axioms exchange_orbit
#print axioms forced_motion
#print axioms recognizes_by_symmetry

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
