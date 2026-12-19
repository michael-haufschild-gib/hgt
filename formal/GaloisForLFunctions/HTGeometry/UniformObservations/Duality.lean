import GaloisForLFunctions.HTGeometry.UniformObservations.Rigidity

/-!
# Observation families and their symmetries

An anonymous family realizes every type of anonymous test and every
possible refinement. Joint closure is then equivalent to transitivity of
the simultaneous symmetry group. A single transitive permutation suffices
to recover all the tests as invariant equivalence relations.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} {C : Set (Setoid X)} {R : Setoid X}

def Symmetry (C : Set (Setoid X)) (e : Equiv.Perm X) : Prop :=
  ∀ R ∈ C, Transports e R R

/-- A purely relational description with no mention of conjunction or size. -/
def Simultaneous (C : Set (Setoid X)) : Prop :=
  (∀ x y, ∃ e : Equiv.Perm X, e x = y ∧ Symmetry C e) ∧
  (∀ R, Anonymous R → ∃ S ∈ C, Relabels R S) ∧
  (∀ R ∈ C, ∀ S ∈ C, CanRefine R S → R ≤ S)

/-- All points occur on a single forward orbit. -/
def TransitiveStep (p : Equiv.Perm X) : Prop := ∀ x y, ∃ k : ℕ, (p : X → X)^[k] x = y

variable [Fintype X] [Nonempty X]

theorem simultaneous_iff (C : Set (Setoid X)) : Simultaneous C ↔ Complete C := by
  constructor
  · rintro ⟨tr, all, lift⟩
    have anon (R : Setoid X) (hr : R ∈ C) : Anonymous R := by
      intro x y
      obtain ⟨e, he, hs⟩ := tr x y
      exact ⟨e, he, hs R hr⟩
    refine ⟨anon, all, lift, ?_⟩
    intro A ha B hb
    have joint : Anonymous (A ⊓ B) := by
      intro x y
      obtain ⟨e, he, hs⟩ := tr x y
      exact ⟨e, he, fun u v => and_congr (hs _ ha u v) (hs _ hb u v)⟩
    obtain ⟨S, hs, he⟩ := all _ joint
    obtain ⟨e, hp⟩ := he.symm
    have la : S ≤ A := lift _ hs _ ha ⟨e, fun x y p => ((hp x y).mp p).1⟩
    have lb : S ≤ B := lift _ hs _ hb ⟨e, fun x y p => ((hp x y).mp p).2⟩
    obtain ⟨i, hi⟩ := (anonymous_iff _).mp joint
    rwa [← (he.uniform hi).eq_of_le hi (le_inf la lb)]
  · intro c
    refine ⟨?_, c.2.1, c.2.2.1⟩
    obtain ⟨T, h, rfl⟩ := c.table
    intro x y
    obtain ⟨e, he, ts⟩ := h.homogeneous x y
    refine ⟨e, he, ?_⟩
    rintro _ ⟨i, hu, rfl⟩
    exact ts i hu.dvd_card

section Translation

variable {n : ℕ} (e : X ≃ ZMod n)

/-- One step in cyclic coordinates pulled back to the points. -/
def step : Equiv.Perm X := e.trans ((Equiv.addRight 1).trans e.symm)

omit [Fintype X] [Nonempty X] in
theorem step_apply (x : X) : e (step e x) = e x + 1 := e.apply_symm_apply _

omit [Fintype X] [Nonempty X] in
private theorem iterated (k : ℕ) (x : X) :
    e ((step e : X → X)^[k] x) = e x + k := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ k ih => rw [Function.iterate_succ_apply', step_apply, ih, Nat.cast_succ, add_assoc]

variable [NeZero n]

omit [Fintype X] [Nonempty X] in
theorem step_transitive : TransitiveStep (step e) := by
  intro x y
  refine ⟨(e y - e x).val, e.injective ?_⟩
  rw [iterated, ZMod.natCast_zmod_val, add_comm, sub_add_cancel]

omit [Fintype X] [Nonempty X] [NeZero n] in
theorem step_keeps (i : ℕ) : Transports (step e) (cyclic e i) (cyclic e i) := by
  intro x y
  rw [cyclic_iff, cyclic_iff, step_apply, step_apply, add_sub_add_right_eq_sub]

omit [Fintype X] [Nonempty X] in
private theorem translation (h : Transports (step e) R R) (a b t : ZMod n) :
    R (e.symm a) (e.symm b) ↔ R (e.symm (a+t)) (e.symm (b+t)) := by
  have walk (k : ℕ) : Transports ((step e)^k) R R := by
    induction k with
    | zero => rw [pow_zero]; exact fun _ _ => Iff.rfl
    | succ k ih =>
      rw [pow_succ']
      exact fun x y => (ih x y).trans (h _ _)
  have move (x : ZMod n) : ((step e)^t.val) (e.symm x) = e.symm (x+t) := by
    apply e.injective
    change e ((step e : X → X)^[t.val] (e.symm x)) = _
    rw [iterated, e.apply_symm_apply, e.apply_symm_apply, ZMod.natCast_zmod_val]
  simpa only [move] using walk t.val (e.symm a) (e.symm b)

private def zeroClass (h : Transports (step e) R R) : AddSubgroup (ZMod n) where
  carrier := {t | R (e.symm t) (e.symm 0)}
  zero_mem' := R.iseqv.refl _
  add_mem' := by
    intro a b ha hb
    have z := (translation e h a 0 b).mp ha
    rw [zero_add] at z
    exact R.iseqv.trans z hb
  neg_mem' := by
    intro a ha
    have z := (translation e h a 0 (-a)).mp ha
    rw [add_neg_cancel, zero_add] at z
    exact R.iseqv.symm z

/-- A step-invariant observation is determined by its zero class. -/
theorem invariant_cyclic (h : Transports (step e) R R) :
    ∃ i, i ∣ Fintype.card X ∧ R = cyclic e i := by
  let H := zeroClass e h
  have anon : Anonymous R := by
    intro x y
    let t := e y - e x
    let p := e.trans ((Equiv.addRight t).trans e.symm)
    have hp (w : X) : p w = e.symm (e w + t) := rfl
    refine ⟨p, ?_, fun u v => ?_⟩
    · rw [hp, show e x + t = e y by unfold t; rw [add_comm, sub_add_cancel],
        e.symm_apply_apply]
    · rw [hp, hp]
      simpa only [e.symm_apply_apply] using translation e h (e u) (e v) t
  obtain ⟨i, hi⟩ := (anonymous_iff R).mp anon
  have size : Fintype.card H = i := by
    change Fintype.card {t : ZMod n // R (e.symm t) (e.symm 0)} = i
    rw [Fintype.card_subtype, ← hi (e.symm 0)]
    apply card_equiv e.symm
    intro t
    simp only [mem_cell, mem_filter, mem_univ, true_and]
    exact ⟨R.iseqv.symm, R.iseqv.symm⟩
  have hn : i ∣ n := by
    have eq := hi.dvd_card
    rwa [Fintype.card_congr e, ZMod.card] at eq
  refine ⟨i, hi.dvd_card, hi.eq_of_le (cyclic_uniform e hn) (Setoid.le_def.mpr ?_)⟩
  intro x y r
  have mem : e x - e y ∈ H := by
    have z := (translation e h (e x) (e y) (-e y)).mp
      (by simpa only [e.symm_apply_apply] using r)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at z
  have torsion := congrArg (fun v : H => (v : ZMod n))
    (card_nsmul_eq_zero (x := (⟨_, mem⟩ : H)))
  rw [size] at torsion
  rw [cyclic_iff, addOrderOf_dvd_iff_nsmul_eq_zero]
  exact torsion

end Translation

/-- The family has a single transitive generator in the sense of invariant
observations. No choice of orientation is asserted. -/
theorem Complete.single_step (c : Complete C) :
    ∃ p : Equiv.Perm X, TransitiveStep p ∧ ∀ R, R ∈ C ↔ Transports p R R := by
  letI : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨e, he⟩ := c.classification
  refine ⟨step e, step_transitive e, fun R => ?_⟩
  rw [he]
  exact ⟨fun ⟨i, _, eq⟩ => eq.symm ▸ step_keeps e i, invariant_cyclic e⟩

/-- Taking all simultaneous symmetries and then their invariant observations
recovers the original family exactly. -/
theorem Complete.recovery (c : Complete C) (R : Setoid X) :
    R ∈ C ↔ ∀ e, Symmetry C e → Transports e R R := by
  obtain ⟨p, _, hp⟩ := c.single_step
  exact ⟨fun hr _ he => he R hr, fun h =>
    (hp R).mpr (h p (fun S hs => (hp S).mp hs))⟩

#print axioms simultaneous_iff
#print axioms Complete.single_step
#print axioms Complete.recovery

end GaloisForLFunctions.HTGeometry.UniformObservations
