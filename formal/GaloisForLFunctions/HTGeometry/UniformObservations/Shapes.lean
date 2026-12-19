import GaloisForLFunctions.HTGeometry.UniformObservations.Duality
import GaloisForLFunctions.HTGeometry.UniformObservations.Multiplicity

/-!
# The intrinsic order of unlabelled observations

Take all anonymous partitions modulo relabelling before making any simultaneous
choice of representatives. They are the reflexive symmetric idempotents of
the forced composition having the same diagonal probe responses everywhere.
Order the classes by possible refinement. Counting identifies this order and
its atoms. The definition of the order uses neither counts nor arithmetic.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

universe u
variable {X : Type u} {R S : Setoid X}

/-- Equality of answers for every diagonal probe, irrespective of the point. -/
def Balanced (A : Passage.Incidence X X) : Prop :=
  ∀ x y (K : Type u), Passage.accepts K A A x x ↔ Passage.accepts K A A y y

theorem balanced_iff [Fintype X] [Nonempty X] (R : Setoid X) :
    Balanced R ↔ Anonymous R := by
  have eq (x : X) : Fintype.card (Passage.Middle R R x x) = (cell R x).card := by
    simp only [Passage.Middle, Fintype.card_subtype]
    apply congrArg Finset.card
    ext y
    rw [mem_filter, mem_cell, and_iff_right (mem_univ y)]
    exact ⟨And.left, fun h => ⟨h, R.iseqv.symm h⟩⟩
  have iff (x y : X) : (∀ K : Type u, Passage.accepts K R R x x ↔
      Passage.accepts K R R y y) ↔ (cell R x).card = (cell R y).card := by
    rw [Passage.same_probes_iff, ← eq x, ← eq y]
    exact ⟨fun ⟨e⟩ => Fintype.card_congr e, fun h => ⟨Fintype.equivOfCardEq h⟩⟩
  rw [anonymous_iff]
  constructor
  · intro h
    let y := Classical.arbitrary X
    exact ⟨_, fun x => (iff x y).mp (h x y)⟩
  · rintro ⟨i, hi⟩ x y
    exact (iff x y).mpr ((hi x).trans (hi y).symm)

/-- A test recognized within the forced calculus, before quotienting by labels. -/
theorem anonymous_idempotents [Fintype X] [Nonempty X] (A : Passage.Incidence X X) :
    ((∀ x, A x x) ∧ (∀ x y, A x y → A y x) ∧ Passage.forced A A = A) ∧ Balanced A ↔
    ∃ E : Setoid X, Anonymous E ∧ A = E.r := by
  rw [Passage.partitions]
  constructor
  · rintro ⟨⟨E, rfl⟩, h⟩
    exact ⟨E, (balanced_iff E).mp h, rfl⟩
  · rintro ⟨E, h, rfl⟩
    exact ⟨⟨E, rfl⟩, (balanced_iff E).mpr h⟩

abbrev Test (X : Type u) := {R : Setoid X // Anonymous R}

def relabelling (X : Type u) : Setoid (Test X) where
  r a b := Relabels a.val b.val
  iseqv := by
    refine ⟨fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩, fun h => Relabels.symm h, ?_⟩
    rintro _ _ _ ⟨e, he⟩ ⟨f, hf⟩
    exact ⟨e.trans f, fun x y => (he x y).trans (hf _ _)⟩

/-- The unlabelled observations of X. -/
def Shape (X : Type u) := Quotient (relabelling X)

namespace Shape

def ofTest (t : Test X) : Shape X := Quotient.mk (relabelling X) t

def rep (q : Shape X) : Test X := Quotient.out (s := relabelling X) q

theorem of_rep (q : Shape X) : ofTest q.rep = q := Quotient.out_eq _

theorem eq_iff (a b : Test X) : ofTest a = ofTest b ↔ Relabels a.val b.val :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := relabelling X) h⟩

/-- Comparison asks whether the readings can be aligned, one pair at a time. -/
def Refines (q r : Shape X) : Prop := CanRefine q.rep.val r.rep.val

/-- No intermediate observation between full resolution and this loss of information. -/
def Atom (q : Shape X) : Prop :=
  ¬(∀ r, q.Refines r) ∧ ∀ r, r.Refines q → r = q ∨ ∀ s, r.Refines s

variable [Fintype X] [Nonempty X]

def width (q : Shape X) : ℕ := (cell q.rep.val (Classical.arbitrary X)).card

def outcomes (q : Shape X) : ℕ := Fintype.card (Quotient q.rep.val)

theorem uniform (q : Shape X) : Uniform q.rep.val q.width := by
  obtain ⟨i, hi⟩ := (anonymous_iff _).mp q.rep.property
  exact fun x => (hi x).trans (hi _).symm

theorem width_of {i : ℕ} (t : Test X) (ht : Uniform t.val i) :
    (ofTest t).width = i := by
  have eq := (eq_iff _ _).mp (of_rep (ofTest t))
  exact eq.symm.uniform ht (Classical.arbitrary X)

theorem size (q : Shape X) : q.width * q.outcomes = Fintype.card X :=
  q.uniform.card_quotient.symm

theorem refines_iff (q r : Shape X) : q.Refines r ↔ q.width ∣ r.width :=
  canRefine_iff q.uniform r.uniform

theorem width_injective : Function.Injective (width (X := X)) := by
  intro a b e
  have ua : Uniform a.rep.val b.width := e ▸ a.uniform
  exact (of_rep a).symm.trans (((eq_iff _ _).mpr (ua.relabels b.uniform)).trans (of_rep b))

theorem width_exists {i : ℕ} (hi : i ∣ Fintype.card X) : ∃ q : Shape X, q.width = i := by
  obtain ⟨R, h⟩ := exists_uniform hi
  exact ⟨ofTest ⟨R, h.anonymous⟩, width_of _ h⟩

instance : PartialOrder (Shape X) where
  le := Refines
  le_refl q := (q.refines_iff q).mpr (dvd_refl _)
  le_trans q r s h k :=
    (q.refines_iff s).mpr (dvd_trans ((q.refines_iff r).mp h) ((r.refines_iff s).mp k))
  le_antisymm q r h k :=
    width_injective (Nat.dvd_antisymm ((q.refines_iff r).mp h) ((r.refines_iff q).mp k))

instance : Fintype (Shape X) :=
  Fintype.ofInjective (fun q : Shape X =>
    (⟨q.width, Nat.lt_succ_of_le (Nat.le_of_dvd Fintype.card_pos q.uniform.dvd_card)⟩ :
      Fin (Fintype.card X + 1))) (fun _ _ h => width_injective (congrArg Fin.val h))

theorem least_iff (q : Shape X) : (∀ r, q.Refines r) ↔ q.width = 1 := by
  obtain ⟨r, hr⟩ := width_exists (one_dvd (Fintype.card X))
  constructor
  · intro h
    exact Nat.dvd_one.mp (hr ▸ ((q.refines_iff r).mp (h r)))
  · intro h r
    exact (q.refines_iff r).mpr (by rw [h]; exact one_dvd _)

theorem atom_iff (q : Shape X) : q.Atom ↔ q.width.Prime := by
  rw [Atom, least_iff]
  constructor
  · rintro ⟨ne, atom⟩
    refine Nat.prime_def.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne q.uniform.pos (Ne.symm ne)), ?_⟩
    intro i hi
    obtain ⟨r, hr⟩ := width_exists (dvd_trans hi q.uniform.dvd_card)
    rcases atom r ((r.refines_iff q).mpr (hr.symm ▸ hi)) with rfl | least
    · exact Or.inr hr.symm
    · exact Or.inl (hr.symm.trans ((least_iff r).mp least))
  · intro p
    refine ⟨p.ne_one, fun r h => ?_⟩
    rcases p.eq_one_or_self_of_dvd _ ((r.refines_iff q).mp h) with e | e
    · exact Or.inr ((least_iff r).mpr e)
    · exact Or.inl (width_injective e)

#print axioms anonymous_idempotents
#print axioms width_injective
#print axioms width_exists
#print axioms atom_iff

end Shape
end GaloisForLFunctions.HTGeometry.UniformObservations
