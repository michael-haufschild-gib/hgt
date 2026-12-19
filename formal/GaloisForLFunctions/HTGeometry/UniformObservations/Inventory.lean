import GaloisForLFunctions.HTGeometry.UniformObservations.Shapes

/-!
# Counting without any choice of simultaneous representatives

Each unlabelled observation gives an inclusive count by its diagonal probes.
Ask for disjoint counts on the order of observations reproducing every such
count. This determines the entire distribution before a cyclic model, a
family on common labels or a basepoint is chosen.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Shape

variable {X : Type*} [Fintype X] [Nonempty X]

theorem diagonal (q : Shape X) (x : X) :
    Passage.capacity q.rep.val q.rep.val x x = q.width := by
  rw [Passage.capacity_eq, ← q.uniform x]
  simp only [Passage.Middle, Fintype.card_subtype]
  apply congrArg Finset.card
  ext y
  rw [mem_filter, mem_cell, and_iff_right (mem_univ y)]
  exact ⟨And.left, fun h => ⟨h, q.rep.val.iseqv.symm h⟩⟩

/-- Partition each inclusive count according to the finest observation responsible. -/
def Accounts (m : Shape X → ℕ) : Prop :=
  ∀ (q : Shape X) (x : X),
    ∑ r : Shape X with r.Refines q, m r = Passage.capacity q.rep.val q.rep.val x x

theorem accounts_iff (m : Shape X → ℕ) :
    Accounts m ↔ ∀ q, ∑ r : Shape X with r.Refines q, m r = q.width := by
  simp only [Accounts, diagonal, forall_const]

theorem accounts_totient : Accounts (fun q : Shape X => q.width.totient) := by
  apply (accounts_iff _).mpr
  intro q
  refine Eq.trans ?_ (Nat.sum_totient q.width)
  refine sum_bij (fun r _ => r.width) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    exact Nat.mem_divisors.mpr ⟨(r.refines_iff q).mp (mem_filter.mp hr).2, q.uniform.pos.ne'⟩
  · exact fun _ _ _ _ eq => width_injective eq
  · intro i hi
    have d := (Nat.mem_divisors.mp hi).1
    obtain ⟨r, hr⟩ := width_exists (dvd_trans d q.uniform.dvd_card)
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, (r.refines_iff q).mpr (hr.symm ▸ d)⟩, hr⟩

/-- Triangular uniqueness uses only strict decrease under proper refinement. -/
theorem accounts_unique {m n : Shape X → ℕ} (hm : Accounts m) (hn : Accounts n) : m = n := by
  have h (k : ℕ) (q : Shape X) (eq : q.width = k) : m q = n q := by
    induction k using Nat.strong_induction_on generalizing q with
    | h k ih =>
      let s := univ.filter fun r : Shape X => r.Refines q
      have mem : q ∈ s := mem_filter.mpr ⟨mem_univ _, (q.refines_iff q).mpr (dvd_refl _)⟩
      have lower : ∑ r ∈ s.erase q, m r = ∑ r ∈ s.erase q, n r := by
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨ne, hs⟩ := mem_erase.mp hr
        have le := Nat.le_of_dvd q.uniform.pos ((r.refines_iff q).mp (mem_filter.mp hs).2)
        exact ih r.width (eq ▸ lt_of_le_of_ne le (fun h => ne (width_injective h))) r rfl
      have e := ((accounts_iff m).mp hm q).trans ((accounts_iff n).mp hn q).symm
      rw [← sum_erase_add s m mem, ← sum_erase_add s n mem, lower] at e
      exact Nat.add_left_cancel e
  exact funext fun q => h _ q rfl

theorem inventory (X : Type*) [Fintype X] [Nonempty X] :
    ∃! m : Shape X → ℕ, Accounts m := ⟨_, accounts_totient, fun _ h =>
      accounts_unique h accounts_totient⟩

/-- Exclusive count obtained solely from the diagonal probes and refinement. -/
def mass : Shape X → ℕ := Classical.choose (inventory X).exists

theorem mass_eq (q : Shape X) : q.mass = q.width.totient :=
  congrFun (accounts_unique (Classical.choose_spec (inventory X).exists) accounts_totient) q

theorem mass_pos (q : Shape X) : 0 < q.mass := by
  rw [mass_eq]
  exact Nat.totient_pos.mpr q.uniform.pos

/-- The distribution on the two separately measured outputs. -/
def distribution (X : Type*) [Fintype X] [Nonempty X] (a b : ℕ) : ℕ :=
  ∑ q : Shape X, if q.width = a ∧ q.outcomes = b then q.mass else 0

theorem distribution_eq (X : Type*) [Fintype X] [Nonempty X] (a b : ℕ) :
    distribution X a b = if a * b = Fintype.card X then a.totient else 0 := by
  unfold distribution
  split
  · next h =>
    obtain ⟨q, ha⟩ := width_exists (show a ∣ Fintype.card X from ⟨b, h.symm⟩)
    have hb : q.outcomes = b := Nat.eq_of_mul_eq_mul_left q.uniform.pos
      (q.size.trans (by rw [ha, h]))
    rw [sum_eq_single_of_mem q (mem_univ q), if_pos ⟨ha, hb⟩, mass_eq, ha]
    intro r _ ne
    exact if_neg (fun e => ne (width_injective (e.1.trans ha.symm)))
  · next h =>
    refine sum_eq_zero fun q _ => if_neg (fun e => h ?_)
    rw [← e.1, ← e.2, q.size]

/-- The point counts of every simultaneous realization agree with this
unlabelled distribution. -/
theorem realized {C : Set (Setoid X)} (c : Simultaneous C) (x : X) :
    multiplicity C x = distribution X := by
  funext a b
  rw [((simultaneous_iff _).mp c).multiplicity, distribution_eq]

theorem source_iff (X : Type*) [Fintype X] [Nonempty X] (a b : ℕ) :
    0 < distribution X a b ↔ a * b = Fintype.card X := by
  rw [distribution_eq]
  split
  · next h =>
    exact iff_of_true (Nat.totient_pos.mpr
      (Nat.pos_of_dvd_of_pos ⟨b, h.symm⟩ Fintype.card_pos)) h
  · next h => exact iff_of_false (lt_irrefl _) h

#print axioms inventory
#print axioms mass_eq
#print axioms distribution_eq
#print axioms realized
#print axioms source_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Shape
