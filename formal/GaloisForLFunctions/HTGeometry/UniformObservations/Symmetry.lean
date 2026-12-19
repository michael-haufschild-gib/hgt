import GaloisForLFunctions.HTGeometry.UniformObservations.Composition

/-!
# Anonymous observations and comparison after relabelling

An observation has no distinguished source point if its stabilizer is
transitive. Its orbit under relabelling is then completely classified by
one cell size. Refinement after some relabelling is a relation between
these orbits, prior to any choice of representatives.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} {R S : Setoid X}

/-- A relabelling of source points that identifies two observations. -/
def Transports (e : Equiv.Perm X) (R S : Setoid X) : Prop :=
  ∀ x y, R x y ↔ S (e x) (e y)

def Anonymous (R : Setoid X) : Prop :=
  ∀ x y, ∃ e : Equiv.Perm X, e x = y ∧ Transports e R R

def Relabels (R S : Setoid X) : Prop := ∃ e : Equiv.Perm X, Transports e R S

/-- The first reading can determine the second after changing the labels. -/
def CanRefine (R S : Setoid X) : Prop :=
  ∃ e : Equiv.Perm X, ∀ x y, R x y → S (e x) (e y)

theorem Relabels.symm (h : Relabels R S) : Relabels S R := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ?_⟩
  simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

theorem Relabels.canRefine (h : Relabels R S) : CanRefine R S := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x y => (he x y).mp⟩

variable [Fintype X] {i j : ℕ}

theorem Transports.card {e : Equiv.Perm X} (h : Transports e R S) (x : X) :
    (cell R x).card = (cell S (e x)).card := by
  apply card_equiv e
  intro y
  rw [mem_cell, mem_cell, h]

theorem Relabels.uniform (h : Relabels R S) (hr : Uniform R i) : Uniform S i := by
  obtain ⟨e, he⟩ := h
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (he.card x).symm.trans (hr x)

theorem Uniform.fibre (h : Uniform R i) (q : Quotient R) :
    Fintype.card {x : X // Quotient.mk R x = q} = i := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  rw [Fintype.card_subtype, ← h x]
  apply congrArg Finset.card
  ext y
  simp only [mem_filter, mem_univ, true_and, Quotient.eq, mem_cell]
  exact ⟨R.iseqv.symm, R.iseqv.symm⟩

/-- Coordinates used to prove transitivity, without a choice of ordering on the quotient. -/
def Uniform.chart (h : Uniform R i) : X ≃ Quotient R × Fin i :=
  (Equiv.sigmaFiberEquiv (Quotient.mk R)).symm.trans
    ((Equiv.sigmaCongrRight fun q => Fintype.equivFinOfCardEq (h.fibre q)).trans
      (Equiv.sigmaEquivProd (Quotient R) (Fin i)))

theorem Uniform.chart_fst (h : Uniform R i) (x : X) :
    (h.chart x).1 = Quotient.mk R x := rfl

theorem Uniform.chart_rel (h : Uniform R i) (x y : X) :
    R x y ↔ (h.chart x).1 = (h.chart y).1 := Quotient.eq.symm

theorem Uniform.anonymous (h : Uniform R i) : Anonymous R := by
  intro x y
  let q := Equiv.swap (h.chart x).1 (h.chart y).1
  let f := Equiv.swap (h.chart x).2 (h.chart y).2
  let e := h.chart.trans ((q.prodCongr f).trans h.chart.symm)
  have he (z : X) : h.chart (e z) = (q (h.chart z).1, f (h.chart z).2) :=
    h.chart.apply_symm_apply _
  refine ⟨e, h.chart.injective ?_, fun a b => ?_⟩
  · rw [he]
    exact Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)
  · rw [h.chart_rel a b, h.chart_rel (e a) (e b), he, he]
    exact q.injective.eq_iff.symm

variable [Nonempty X]

theorem anonymous_iff (R : Setoid X) : Anonymous R ↔ ∃ i, Uniform R i := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.anonymous⟩
  let x := Classical.arbitrary X
  refine ⟨(cell R x).card, fun y => ?_⟩
  obtain ⟨e, ey, he⟩ := h y x
  rw [← ey]
  exact he.card y

/-- The size of one cell is complete on anonymous observations up to relabelling. -/
theorem Uniform.relabels (hr : Uniform R i) (hs : Uniform S i) : Relabels R S := by
  have same : Fintype.card (Quotient R) = Fintype.card (Quotient S) :=
    Nat.eq_of_mul_eq_mul_left hr.pos (hr.card_quotient.symm.trans hs.card_quotient)
  let q := Fintype.equivOfCardEq same
  let e := hr.chart.trans ((q.prodCongr (Equiv.refl (Fin i))).trans hs.chart.symm)
  have he (z : X) : hs.chart (e z) = (q (hr.chart z).1, (hr.chart z).2) :=
    hs.chart.apply_symm_apply _
  refine ⟨e, fun x y => ?_⟩
  rw [hr.chart_rel, hs.chart_rel, he, he]
  exact q.injective.eq_iff.symm

theorem exists_uniform (hi : i ∣ Fintype.card X) : ∃ R : Setoid X, Uniform R i := by
  obtain ⟨T, hT⟩ := optimal_exists X
  exact ⟨T i, hT.uniform hi⟩

theorem canRefine_iff (hr : Uniform R i) (hs : Uniform S j) :
    CanRefine R S ↔ i ∣ j := by
  constructor
  · rintro ⟨e, he⟩
    let Q := Setoid.ker fun x => Quotient.mk S (e x)
    have tr : Relabels Q S := ⟨e, fun _ _ => Setoid.ker_def.trans Quotient.eq⟩
    exact hr.dvd_of_le (tr.symm.uniform hs)
      (Setoid.le_def.mpr fun p => Quotient.sound (he _ _ p))
  · intro hij
    obtain ⟨T, h⟩ := optimal_exists X
    obtain ⟨e, he⟩ := hr.relabels (h.uniform hr.dvd_card)
    obtain ⟨f, hf⟩ := (h.uniform hs.dvd_card).relabels hs
    have le := (h.refines_iff hr.dvd_card hs.dvd_card).mpr hij
    exact ⟨e.trans f, fun x y xy =>
      (hf _ _).mp (Setoid.le_def.mp le ((he x y).mp xy))⟩

omit [Fintype X] [Nonempty X] in
/-- A test fixed by *every* relabelling either separates everything or nothing. -/
theorem invariant_iff (R : Setoid X) :
    (∀ e : Equiv.Perm X, Transports e R R) ↔ R = ⊥ ∨ R = ⊤ := by
  constructor
  · intro inv
    by_cases sep : ∀ x y, R x y → x = y
    · exact Or.inl (le_bot_iff.mp (Setoid.le_def.mpr (fun p => sep _ _ p)))
    push Not at sep
    obtain ⟨a, b, ab, ne⟩ := sep
    right
    apply Setoid.eq_top_iff.mpr
    intro x y
    by_cases xy : x = y
    · exact xy ▸ R.iseqv.refl _
    let e := Equiv.swap a x
    have ex : e a = x := Equiv.swap_apply_left _ _
    have xe : x ≠ e b := by rw [← ex]; exact e.injective.ne ne
    have z := (inv (Equiv.swap (e b) y) (e a) (e b)).mp ((inv e a b).mp ab)
    rwa [ex, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne xe xy] at z
  · rintro (rfl | rfl) e x y
    · exact e.injective.eq_iff.symm
    · exact Iff.rfl

#print axioms anonymous_iff
#print axioms Uniform.relabels
#print axioms canRefine_iff
#print axioms invariant_iff

end GaloisForLFunctions.HTGeometry.UniformObservations
