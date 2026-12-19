import GaloisForLFunctions.HTGeometry.UniformObservations.Symmetry
import GaloisForLFunctions.HTGeometry.UniformObservations.Intersections

/-!
# Joint representatives of anonymous observations

The input is a finite set. Consider families of equivalence relations up to
permutations of that set. A simultaneous choice must realize all possible
refinements and allow observations to be read together. The definition uses
no numerical sizes, ordering of the points, arithmetic or variational score.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*}

/-- Represent every anonymous observation, realize every refinement possible
after relabelling, and include the actual joint reading of each pair. -/
def Complete (C : Set (Setoid X)) : Prop :=
  (∀ R ∈ C, Anonymous R) ∧
  (∀ R, Anonymous R → ∃ S ∈ C, Relabels R S) ∧
  (∀ R ∈ C, ∀ S ∈ C, CanRefine R S → R ≤ S) ∧
  (∀ R ∈ C, ∀ S ∈ C, R ⊓ S ∈ C)

/-- All distinctions preserved by observations that identify the two given points. -/
abbrev common (C : Set (Setoid X)) (x y : X) : Setoid X :=
  sInf {R | R ∈ C ∧ R x y}

variable [Fintype X]

/-- Count the indistinguishable points and the remaining distinguishable classes. -/
def sizes (C : Set (Setoid X)) (x y : X) : ℕ × ℕ :=
  ((cell (common C x y) x).card, Fintype.card (Quotient (common C x y)))

def multiplicity (C : Set (Setoid X)) (x : X) (a b : ℕ) : ℕ :=
  (univ.filter fun y => sizes C x y = (a, b)).card

def readings (T : Table X) : Set (Setoid X) :=
  {R | ∃ i, Uniform (T i) i ∧ T i = R}

variable [Nonempty X] {T : Table X} {C : Set (Setoid X)}

theorem Optimal.complete (h : Optimal T) : Complete (readings T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, hi, rfl⟩
    exact hi.anonymous
  · intro R hR
    obtain ⟨i, hi⟩ := (anonymous_iff R).mp hR
    have hu := h.uniform hi.dvd_card
    exact ⟨T i, ⟨i, hu, rfl⟩, hi.relabels hu⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ can
    exact (h.refines_iff hi.dvd_card hj.dvd_card).mpr ((canRefine_iff hi hj).mp can)
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact ⟨i.gcd j, h.uniform (dvd_trans (Nat.gcd_dvd_left _ _) hi.dvd_card),
      (h.inf_eq hi.dvd_card hj.dvd_card).symm⟩

theorem Complete.realize (c : Complete C) {i : ℕ} (hi : i ∣ Fintype.card X) :
    ∃ R ∈ C, Uniform R i := by
  obtain ⟨R, hr⟩ := exists_uniform hi
  obtain ⟨S, hs, e⟩ := c.2.1 R hr.anonymous
  exact ⟨S, hs, e.uniform hr⟩

omit [Fintype X] [Nonempty X] in
theorem Complete.unique (c : Complete C) {R S : Setoid X} (hr : R ∈ C) (hs : S ∈ C)
    (e : Relabels R S) : R = S :=
  le_antisymm (c.2.2.1 R hr S hs e.canRefine) (c.2.2.1 S hs R hr e.symm.canRefine)

/-- Every compatible family of representatives attains the numerical optimum. -/
theorem Complete.table (c : Complete C) : ∃ T : Table X, Optimal T ∧ readings T = C := by
  have chooseT (i : ℕ) : ∃ R : Setoid X, i ∣ Fintype.card X → R ∈ C ∧ Uniform R i := by
    by_cases hi : i ∣ Fintype.card X
    · obtain ⟨R, hr, hu⟩ := c.realize hi
      exact ⟨R, fun _ => ⟨hr, hu⟩⟩
    · exact ⟨⊥, fun h => (hi h).elim⟩
  choose T ht using chooseT
  refine ⟨T, (optimal_iff T).mpr ?_, ?_⟩
  · intro i j hi hj
    have hg := dvd_trans (Nat.gcd_dvd_left i j) hi
    obtain ⟨mi, ui⟩ := ht i hi
    obtain ⟨mj, uj⟩ := ht j hj
    obtain ⟨mg, ug⟩ := ht _ hg
    have li := c.2.2.1 _ mg _ mi ((canRefine_iff ug ui).mpr (Nat.gcd_dvd_left _ _))
    have lj := c.2.2.1 _ mg _ mj ((canRefine_iff ug uj).mpr (Nat.gcd_dvd_right _ _))
    obtain ⟨k, uk⟩ := (anonymous_iff _).mp (c.1 _ (c.2.2.2 _ mi _ mj))
    have ek := Nat.dvd_antisymm (ui.joint_dvd uj uk) (ug.dvd_of_le uk (le_inf li lj))
    exact ek ▸ uk
  · ext R
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (ht _ hi.dvd_card).1
    · intro hr
      obtain ⟨i, ui⟩ := (anonymous_iff R).mp (c.1 R hr)
      obtain ⟨mi, hu⟩ := ht _ ui.dvd_card
      exact ⟨i, hu, c.unique mi hr (hu.relabels ui)⟩

theorem complete_iff (C : Set (Setoid X)) :
    Complete C ↔ ∃ T : Table X, Optimal T ∧ readings T = C := by
  refine ⟨Complete.table, ?_⟩
  rintro ⟨T, hT, rfl⟩
  exact hT.complete

theorem Optimal.common_eq (h : Optimal T) (x y : X) :
    common (readings T) x y = T (loss T x y) := by
  refine le_antisymm (sInf_le ?_) (le_sInf ?_)
  · exact ⟨⟨_, (h.loss_spec x y).1, rfl⟩, (h.loss_spec x y).2⟩
  · rintro _ ⟨⟨_, hu, rfl⟩, hy⟩
    exact h.finest x y hu hy

theorem Optimal.sizes_eq (h : Optimal T) (x y : X) :
    sizes (readings T) x y = report T x y := by
  unfold sizes report
  rw [h.common_eq, (h.loss_spec x y).1 x]

theorem Complete.least (c : Complete C) (x y : X) :
    common C x y ∈ C ∧ common C x y x y ∧
      ∀ R ∈ C, R x y → common C x y ≤ R := by
  obtain ⟨T, h, rfl⟩ := c.table
  rw [h.common_eq]
  refine ⟨⟨_, (h.loss_spec x y).1, rfl⟩, (h.loss_spec x y).2, ?_⟩
  rintro _ ⟨i, hu, rfl⟩ hy
  exact h.finest x y hu hy

theorem Complete.support (c : Complete C) (x : X) (a b : ℕ) :
    (∃ y, sizes C x y = (a,b)) ↔ a * b = Fintype.card X := by
  obtain ⟨T, h, rfl⟩ := c.table
  simp_rw [h.sizes_eq]
  exact h.support x a b

theorem Complete.multiplicity (c : Complete C) (x : X) (a b : ℕ) :
    multiplicity C x a b = if a * b = Fintype.card X then a.totient else 0 := by
  obtain ⟨T, h, rfl⟩ := c.table
  unfold UniformObservations.multiplicity
  simp_rw [h.sizes_eq]
  exact h.count_eq x a b

theorem complete_exists (X : Type*) [Fintype X] [Nonempty X] :
    ∃ C : Set (Setoid X), Complete C := by
  obtain ⟨T, h⟩ := optimal_exists X
  exact ⟨_, h.complete⟩

/-- A single unmarked count law exists. It works for every representative
family and every starting point on the same finite set. -/
theorem unique_law (X : Type*) [Fintype X] [Nonempty X] :
    ∃! m : ℕ → ℕ → ℕ, ∀ C : Set (Setoid X), Complete C →
      ∀ x : X, multiplicity C x = m := by
  let m := fun a b : ℕ => if a * b = Fintype.card X then a.totient else 0
  have eq (C : Set (Setoid X)) (c : Complete C) (x : X) : multiplicity C x = m :=
    funext fun a => funext fun b => c.multiplicity x a b
  refine ⟨m, eq, ?_⟩
  intro m' hm
  obtain ⟨C, c⟩ := complete_exists X
  let x := Classical.arbitrary X
  exact (hm C c x).symm.trans (eq C c x)

/-- The sole inputs are a finite nonempty type and equality of its points. -/
theorem unlabelled_composition (X : Type*) [Fintype X] [Nonempty X] :
    (∃ C : Set (Setoid X), Complete C) ∧
    ∀ C : Set (Setoid X), Complete C → ∀ x : X, ∀ a b : ℕ,
      ((∃ y, sizes C x y = (a,b)) ↔ a * b = Fintype.card X) ∧
      multiplicity C x a b = if a * b = Fintype.card X then a.totient else 0 :=
  ⟨complete_exists X, fun _ c x a b => ⟨c.support x a b, c.multiplicity x a b⟩⟩

#print axioms complete_iff
#print axioms Complete.least
#print axioms unique_law
#print axioms unlabelled_composition

end GaloisForLFunctions.HTGeometry.UniformObservations
