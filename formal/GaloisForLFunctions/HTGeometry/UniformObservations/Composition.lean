import GaloisForLFunctions.HTGeometry.UniformObservations.Extremum

/-!
# The output law of a least identification

Merge two points by the finest successful observation still unable to separate
them. Report the size of a cell and the number of cells. Both are read off the
partition. The ordered pairs and all their multiplicities follow from optimality.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X]

/-- Smallest successful ambiguity still compatible with identifying the pair. -/
def loss (T : Table X) (x y : X) : ℕ :=
  sInf {i | Uniform (T i) i ∧ T i x y}

/-- The two sizes are observed separately, without using a product or division. -/
def report (T : Table X) (x y : X) : ℕ × ℕ :=
  (loss T x y, Fintype.card (Quotient (T (loss T x y))))

def count (T : Table X) (x : X) (a b : ℕ) : ℕ :=
  (univ.filter fun y => report T x y = (a, b)).card

theorem uniform_top (X : Type*) [Fintype X] : Uniform (⊤ : Setoid X) (Fintype.card X) := by
  intro x
  have e : cell (⊤ : Setoid X) x = univ := by
    ext y
    simp only [mem_cell, mem_univ, iff_true]
    exact Setoid.eq_top_iff.mp rfl x y
  rw [e, card_univ]

theorem uniform_bot (X : Type*) [Fintype X] : Uniform (⊥ : Setoid X) 1 := by
  intro x
  have e : cell (⊥ : Setoid X) x = {x} := by
    ext y
    rw [mem_cell, Setoid.bot_def, mem_singleton, eq_comm]
  rw [e, card_singleton]

variable [Nonempty X] {T : Table X} {i j : ℕ}

theorem Optimal.indiscrete (h : Optimal T) : T (Fintype.card X) = ⊤ :=
  (h.uniform (dvd_refl _)).eq_of_le (uniform_top X) le_top

theorem Optimal.discrete (h : Optimal T) : T 1 = ⊥ :=
  ((uniform_bot X).eq_of_le (h.uniform (one_dvd _)) bot_le).symm

theorem Optimal.loss_spec (h : Optimal T) (x y : X) :
    Uniform (T (loss T x y)) (loss T x y) ∧ T (loss T x y) x y := by
  apply Nat.sInf_mem (s := {i | Uniform (T i) i ∧ T i x y})
  exact ⟨Fintype.card X, h.uniform (dvd_refl _), Setoid.eq_top_iff.mp h.indiscrete x y⟩

theorem Optimal.loss_dvd (h : Optimal T) (x y : X) : loss T x y ∣ Fintype.card X :=
  (h.loss_spec x y).1.dvd_card

/-- The numerically smallest successful cell is also the finest one by inclusion. -/
theorem Optimal.rel_iff (h : Optimal T) (hi : i ∣ Fintype.card X) (x y : X) :
    T i x y ↔ loss T x y ∣ i := by
  have hl := h.loss_dvd x y
  refine ⟨fun hy => ?_, fun hd =>
    Setoid.le_def.mp ((h.refines_iff hl hi).mpr hd) (h.loss_spec x y).2⟩
  have both : (T (loss T x y) ⊓ T i) x y := ⟨(h.loss_spec x y).2, hy⟩
  rw [h.inf_eq hl hi] at both
  have lower : loss T x y ≤ (loss T x y).gcd i :=
    Nat.sInf_le (s := {j | Uniform (T j) j ∧ T j x y})
      ⟨h.uniform (dvd_trans (Nat.gcd_dvd_right _ _) hi), both⟩
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm
    (Nat.le_of_dvd (h.loss_spec x y).1.pos (Nat.gcd_dvd_left _ _)) lower)

theorem Optimal.finest (h : Optimal T) (x y : X) (hi : Uniform (T i) i) (hy : T i x y) :
    T (loss T x y) ≤ T i :=
  (h.refines_iff (h.loss_dvd x y) hi.dvd_card).mpr ((h.rel_iff hi.dvd_card x y).mp hy)

theorem Optimal.loss_one_iff (h : Optimal T) (x y : X) : loss T x y = 1 ↔ x = y := by
  have p := h.rel_iff (one_dvd _) x y
  rw [h.discrete, Setoid.bot_def, Nat.dvd_one] at p
  exact p.symm

theorem Optimal.loss_symm (h : Optimal T) (x y : X) : loss T x y = loss T y x := by
  apply Nat.dvd_antisymm
  · exact (h.rel_iff (h.loss_dvd y x) x y).mp
      ((T _).iseqv.symm (h.loss_spec y x).2)
  · exact (h.rel_iff (h.loss_dvd x y) y x).mp
      ((T _).iseqv.symm (h.loss_spec x y).2)

theorem Optimal.loss_triangle (h : Optimal T) (x y z : X) :
    loss T x z ∣ (loss T x y).lcm (loss T y z) := by
  have hd := Nat.lcm_dvd (h.loss_dvd x y) (h.loss_dvd y z)
  apply (h.rel_iff hd x z).mp
  exact (T _).iseqv.trans ((h.rel_iff hd x y).mpr (Nat.dvd_lcm_left _ _))
    ((h.rel_iff hd y z).mpr (Nat.dvd_lcm_right _ _))

def shell (T : Table X) (x : X) (i : ℕ) : ℕ :=
  (univ.filter fun y => loss T x y = i).card

theorem Optimal.ball (h : Optimal T) (x : X) (hi : i ∣ Fintype.card X) :
    ∑ d ∈ i.divisors, shell T x d = i := by
  have hi0 := (h.uniform hi).pos.ne'
  have eq : (univ.filter fun y => loss T x y ∈ i.divisors) = cell (T i) x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Nat.mem_divisors, hi0, ne_eq, not_false_eq_true,
      and_true, mem_cell, h.rel_iff hi]
  unfold shell
  rw [sum_card_fiberwise_eq_card_filter, eq, h.uniform hi x]

/-- Exact multiplicities from ball sizes by inversion, without choosing cyclic coordinates. -/
theorem Optimal.shell_eq (h : Optimal T) (x : X) (hi : i ∣ Fintype.card X) :
    shell T x i = i.totient := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi0 := (h.uniform hi).pos.ne'
    have e := (h.ball x hi).trans (Nat.sum_totient i).symm
    rw [← Nat.cons_self_properDivisors hi0, sum_cons, sum_cons] at e
    have proper : ∑ d ∈ i.properDivisors, shell T x d = ∑ d ∈ i.properDivisors, d.totient := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
      exact ih d hlt (dvd_trans hdvd hi)
    rw [proper] at e
    exact Nat.add_right_cancel e

theorem Optimal.size (h : Optimal T) (x y : X) :
    (report T x y).1 * (report T x y).2 = Fintype.card X :=
  (h.loss_spec x y).1.card_quotient.symm

theorem Optimal.report_iff (h : Optimal T) (x y : X) (a b : ℕ) :
    report T x y = (a, b) ↔ loss T x y = a ∧ a * b = Fintype.card X := by
  constructor
  · intro he
    have hs := h.size x y
    rw [he] at hs
    exact ⟨congrArg Prod.fst he, hs⟩
  · rintro ⟨rfl, he⟩
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (h.loss_spec x y).1.pos
      ((h.size x y).trans he.symm))

/-- The joint law is unique even when distinct optimal tables separate different pairs. -/
theorem Optimal.count_eq (h : Optimal T) (x : X) (a b : ℕ) :
    count T x a b = if a * b = Fintype.card X then a.totient else 0 := by
  by_cases hab : a * b = Fintype.card X
  · have hd : a ∣ Fintype.card X := ⟨b, hab.symm⟩
    have eq : (univ.filter fun y => report T x y = (a,b)) =
        univ.filter fun y => loss T x y = a := by
      ext y
      simp only [mem_filter, h.report_iff, hab, and_true]
    rw [count, eq, if_pos hab]
    exact h.shell_eq x hd
  · rw [count, if_neg hab, card_filter_eq_zero_iff]
    exact fun y _ he => hab ((h.report_iff x y a b).mp he).2

/-- All positive ordered factor pairs actually occur. -/
theorem Optimal.support (h : Optimal T) (x : X) (a b : ℕ) :
    (∃ y, report T x y = (a,b)) ↔ a * b = Fintype.card X := by
  refine ⟨fun ⟨y, hy⟩ => ((h.report_iff x y a b).mp hy).2, fun hab => ?_⟩
  have hp : 0 < count T x a b := by
    rw [h.count_eq x a b, if_pos hab]
    exact Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos ⟨b, hab.symm⟩ Fintype.card_pos)
  obtain ⟨y, hy⟩ := card_pos.mp hp
  exact ⟨y, (mem_filter.mp hy).2⟩

/-- An unconditional construction on every finite nonempty source. -/
theorem composition_from_observations (X : Type*) [Fintype X] [Nonempty X] :
    (∃ T : Table X, Optimal T) ∧
    ∀ T : Table X, Optimal T → ∀ x : X, ∀ a b : ℕ,
      ((∃ y, report T x y = (a, b)) ↔ a * b = Fintype.card X) ∧
      count T x a b = if a * b = Fintype.card X then a.totient else 0 :=
  ⟨optimal_exists X, fun _ h x a b => ⟨h.support x a b, h.count_eq x a b⟩⟩

#print axioms Optimal.finest
#print axioms Optimal.loss_one_iff
#print axioms Optimal.loss_symm
#print axioms Optimal.loss_triangle
#print axioms composition_from_observations

end GaloisForLFunctions.HTGeometry.UniformObservations
