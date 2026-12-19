import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Joint ambiguity of finite observations

A test is an equivalence relation. A request for size `i` asks that each
reading leave exactly `i` possible source points. A pair earns its common
cell size if both requests are met and the joint reading is uniform. All
other pairs earn zero. Maximization is over arbitrary tables of tests.

Counting bounds the uniform joint size. A cyclic labelling attains every
bound simultaneously. No labelling enters the optimization.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X]

def cell (R : Setoid X) (x : X) : Finset X := univ.filter (R x)

@[simp] theorem mem_cell {R : Setoid X} {x y : X} : y ∈ cell R x ↔ R x y := by
  simp [cell]

def Uniform (R : Setoid X) (i : ℕ) : Prop := ∀ x, (cell R x).card = i

/-- Tests need satisfy no compatibility or order before maximization. -/
abbrev Table (X : Type*) := ℕ → Setoid X

def joint (T : Table X) (i j : ℕ) : ℕ :=
  if h : ∃ k, Uniform (T i) i ∧ Uniform (T j) j ∧ Uniform (T i ⊓ T j) k
  then h.choose else 0

def score (T : Table X) : ℕ :=
  ∑ i ∈ Icc 1 (Fintype.card X), ∑ j ∈ Icc 1 (Fintype.card X), joint T i j

def Optimal (T : Table X) : Prop := ∀ S : Table X, score S ≤ score T

variable {R S : Setoid X} {i j k : ℕ} {T : Table X}

theorem Uniform.card_quotient (h : Uniform R i) :
    Fintype.card X = i * Fintype.card (Quotient R) := by
  have hm : Set.MapsTo (Quotient.mk R) (↑(univ : Finset X))
      (↑(univ : Finset (Quotient R))) := fun _ _ => mem_univ _
  rw [← card_univ, card_eq_sum_card_fiberwise hm, mul_comm]
  apply sum_const_nat
  intro q _
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have he : (univ.filter fun y => Quotient.mk R y = Quotient.mk R x) = cell R x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_cell, Quotient.eq]
    exact ⟨R.iseqv.symm, R.iseqv.symm⟩
  rw [he, h x]

theorem Uniform.dvd_card (h : Uniform R i) : i ∣ Fintype.card X :=
  ⟨_, h.card_quotient⟩

theorem Uniform.eq_of_le (hr : Uniform R i) (hs : Uniform S i) (h : R ≤ S) :
    R = S := by
  apply Setoid.ext
  intro x y
  have he : cell R x = cell S x := eq_of_subset_of_card_le
    (fun _ hz => mem_cell.mpr (Setoid.le_def.mp h (mem_cell.mp hz))) (by rw [hr x, hs x])
  rw [← mem_cell, ← mem_cell, he]

variable [Nonempty X]

theorem Uniform.pos (h : Uniform R i) : 0 < i :=
  Nat.pos_of_dvd_of_pos h.dvd_card Fintype.card_pos

/-- Every coarse cell is tiled by whole fine cells. -/
theorem Uniform.dvd_of_le (hr : Uniform R i) (hs : Uniform S j) (le : R ≤ S) : i ∣ j := by
  let x : X := Classical.arbitrary X
  let qs := (cell S x).image (Quotient.mk R)
  have hm : Set.MapsTo (Quotient.mk R) (↑(cell S x)) (↑qs) :=
    fun _ hy => mem_image_of_mem _ hy
  refine ⟨qs.card, ?_⟩
  rw [← hs x, card_eq_sum_card_fiberwise hm, mul_comm]
  apply sum_const_nat
  intro q hq
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
  have he : ((cell S x).filter fun z => Quotient.mk R z = Quotient.mk R y) = cell R y := by
    ext z
    rw [mem_filter, mem_cell, mem_cell, Quotient.eq]
    exact ⟨fun p => R.iseqv.symm p.2, fun h =>
      ⟨S.iseqv.trans (mem_cell.mp hy) (Setoid.le_def.mp le h), R.iseqv.symm h⟩⟩
  rw [he, hr y]

theorem Uniform.joint_dvd (hr : Uniform R i) (hs : Uniform S j)
    (h : Uniform (R ⊓ S) k) : k ∣ i.gcd j :=
  Nat.dvd_gcd (h.dvd_of_le hr inf_le_left) (h.dvd_of_le hs inf_le_right)

theorem joint_eq (a : Uniform (T i) i) (b : Uniform (T j) j)
    (c : Uniform (T i ⊓ T j) k) : joint T i j = k := by
  have h : ∃ l, Uniform (T i) i ∧ Uniform (T j) j ∧ Uniform (T i ⊓ T j) l :=
    ⟨k, a, b, c⟩
  rw [joint, dif_pos h]
  exact (h.choose_spec.2.2 (Classical.arbitrary X)).symm.trans (c _)

def bound (n i j : ℕ) : ℕ := if i ∣ n ∧ j ∣ n then i.gcd j else 0

theorem joint_le (T : Table X) (i j : ℕ) : joint T i j ≤ bound (Fintype.card X) i j := by
  unfold joint
  split
  · next h =>
    obtain ⟨a, b, c⟩ := h.choose_spec
    rw [bound, if_pos ⟨a.dvd_card, b.dvd_card⟩]
    exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) a.pos)
      (a.joint_dvd b c)
  · exact Nat.zero_le _

section Cyclic

variable {n : ℕ}

/-- Cyclic coordinates give a witness for the extremum. -/
abbrev cyclic (e : X ≃ ZMod n) : Table X := fun d => Setoid.ker fun x => d • e x

omit [Fintype X] [Nonempty X] in
theorem cyclic_iff (e : X ≃ ZMod n) (d : ℕ) (x y : X) :
    cyclic e d x y ↔ addOrderOf (e x - e y) ∣ d := by
  rw [cyclic, Setoid.ker_def, addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]

omit [Fintype X] [Nonempty X] in
theorem cyclic_inf (e : X ≃ ZMod n) (i j : ℕ) :
    cyclic e i ⊓ cyclic e j = cyclic e (i.gcd j) := by
  apply Setoid.ext
  intro x y
  rw [Setoid.inf_iff_and, cyclic_iff, cyclic_iff, cyclic_iff, Nat.dvd_gcd_iff]

omit [Nonempty X] in
theorem cyclic_uniform [NeZero n] (e : X ≃ ZMod n) (hi : i ∣ n) : Uniform (cyclic e i) i := by
  intro x
  have hip := Nat.pos_of_dvd_of_pos hi (NeZero.pos n)
  calc
    _ = (univ.filter fun a : ZMod n => i • a = 0).card := by
      apply card_equiv (e.trans (Equiv.subLeft (e x)))
      intro y
      simp only [mem_cell, cyclic_iff, mem_filter, mem_univ, true_and,
        addOrderOf_dvd_iff_nsmul_eq_zero]
      rfl
    _ = ∑ d ∈ i.divisors, (univ.filter fun a : ZMod n => addOrderOf a = d).card :=
      (sum_card_addOrderOf_eq_card_nsmul_eq_zero hip.ne').symm
    _ = ∑ d ∈ i.divisors, d.totient := by
      refine sum_congr rfl fun d hd => ?_
      apply IsAddCyclic.card_addOrderOf_eq_totient
      rw [ZMod.card]
      exact dvd_trans (Nat.mem_divisors.mp hd).1 hi
    _ = i := Nat.sum_totient i

end Cyclic

/-- No cyclic structure on the input is required. -/
theorem simultaneous_attainment (X : Type*) [Fintype X] [Nonempty X] :
    ∃ T : Table X, ∀ i j, joint T i j = bound (Fintype.card X) i j := by
  letI : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
  let e : X ≃ ZMod (Fintype.card X) := Fintype.equivOfCardEq (ZMod.card _).symm
  refine ⟨cyclic e, fun i j => ?_⟩
  by_cases h : i ∣ Fintype.card X ∧ j ∣ Fintype.card X
  · rw [bound, if_pos h]
    apply joint_eq (cyclic_uniform e h.1) (cyclic_uniform e h.2)
    rw [cyclic_inf]
    exact cyclic_uniform e (dvd_trans (Nat.gcd_dvd_left i j) h.1)
  · apply le_antisymm (joint_le _ _ _)
    rw [bound, if_neg h]
    exact Nat.zero_le _

private theorem domain (hi : i ∣ Fintype.card X) : i ∈ Icc 1 (Fintype.card X) :=
  mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hi Fintype.card_pos, Nat.le_of_dvd Fintype.card_pos hi⟩

theorem optimal_exists (X : Type*) [Fintype X] [Nonempty X] : ∃ T : Table X, Optimal T := by
  obtain ⟨T, h⟩ := simultaneous_attainment X
  refine ⟨T, fun S => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_⟩
  rw [h]
  exact joint_le S i j

/-- Equality of the total scores forces equality at every pair of feasible sizes. -/
theorem Optimal.meet (h : Optimal T) (hi : i ∣ Fintype.card X) (hj : j ∣ Fintype.card X) :
    Uniform (T i ⊓ T j) (i.gcd j) := by
  obtain ⟨S, hS⟩ := simultaneous_attainment X
  have le (a b : ℕ) : joint T a b ≤ joint S a b := by rw [hS]; exact joint_le T a b
  have eq : score T = score S :=
    le_antisymm (sum_le_sum fun a _ => sum_le_sum fun b _ => le a b) (h S)
  have row := (sum_eq_sum_iff_of_le
    (fun a _ => sum_le_sum fun b _ => le a b)).mp eq i (domain hi)
  have entry := (sum_eq_sum_iff_of_le (fun b _ => le i b)).mp row j (domain hj)
  rw [hS, bound, if_pos ⟨hi, hj⟩] at entry
  unfold joint at entry
  split at entry
  · next he => rw [← entry]; exact he.choose_spec.2.2
  · have hp := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left i j) (Nat.pos_of_dvd_of_pos hi
      Fintype.card_pos)
    exact (hp.ne' entry.symm).elim

theorem Optimal.uniform (h : Optimal T) (hi : i ∣ Fintype.card X) : Uniform (T i) i := by
  simpa only [inf_idem, Nat.gcd_self] using h.meet hi hi

theorem optimal_iff (T : Table X) :
    Optimal T ↔ ∀ i j, i ∣ Fintype.card X → j ∣ Fintype.card X →
      Uniform (T i ⊓ T j) (i.gcd j) := by
  refine ⟨fun h _ _ => h.meet, fun h S => ?_⟩
  have single {d : ℕ} (hd : d ∣ Fintype.card X) : Uniform (T d) d := by
    simpa only [inf_idem, Nat.gcd_self] using h d d hd hd
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => (joint_le S i j).trans ?_
  unfold bound
  split
  · next p => exact (joint_eq (single p.1) (single p.2) (h i j p.1 p.2)).ge
  · exact Nat.zero_le _

/-- Refinement order is recovered from the optimal joint readings. -/
theorem Optimal.refines_iff (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) : T i ≤ T j ↔ i ∣ j := by
  refine ⟨fun le => (h.uniform hi).dvd_of_le (h.uniform hj) le, fun hij => ?_⟩
  have meet := h.meet hi hj
  rw [Nat.gcd_eq_left hij] at meet
  exact inf_eq_left.mp (meet.eq_of_le (h.uniform hi) inf_le_left)

theorem Optimal.inf_eq (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) : T i ⊓ T j = T (i.gcd j) := by
  have hg := dvd_trans (Nat.gcd_dvd_left i j) hi
  exact ((h.uniform hg).eq_of_le (h.meet hi hj) (le_inf
    ((h.refines_iff hg hi).mpr (Nat.gcd_dvd_left _ _))
    ((h.refines_iff hg hj).mpr (Nat.gcd_dvd_right _ _)))).symm

#print axioms simultaneous_attainment
#print axioms optimal_exists
#print axioms optimal_iff
#print axioms Optimal.refines_iff
#print axioms Optimal.inf_eq

end GaloisForLFunctions.HTGeometry.UniformObservations
