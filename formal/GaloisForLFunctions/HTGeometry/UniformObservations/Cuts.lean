import GaloisForLFunctions.HTGeometry.UniformObservations.Shapes

/-!
# The size of a cut and the index of a refinement

Direct constructions using only finite fibres. On an aligned pair of
observations, count the distinct finer answers inside one coarser cell.
The result is independent of the alignment and the cell. No cyclic
model, divisor inversion or factorization theorem is required.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

/-- Equal fibres in a rectangular presentation of an observation. -/
theorem uniform_coordinate {X A B : Type*} [Fintype X] [Fintype B] (e : X ≃ A × B) :
    Uniform (Setoid.ker fun x => (e x).1) (Fintype.card B) := by
  intro x
  rw [← card_univ]
  refine card_bij (fun y _ => (e y).2) (fun _ _ => mem_univ _) ?_ ?_
  · intro y hy z hz h
    have ay := Setoid.ker_def.mp (mem_cell.mp hy)
    have az := Setoid.ker_def.mp (mem_cell.mp hz)
    exact e.injective (Prod.ext (ay.symm.trans az) h)
  · intro b _
    refine ⟨e.symm ((e x).1, b), mem_cell.mpr (Setoid.ker_def.mpr ?_), ?_⟩ <;>
      simp only [e.apply_symm_apply]

namespace Shape

variable {X : Type*} [Fintype X] [Nonempty X] {a b : ℕ}

/-- The support law already holds for the unlabelled observations individually. -/
theorem cut_iff :
    (∃ q : Shape X, q.width = a ∧ q.outcomes = b) ↔ a*b = Fintype.card X := by
  constructor
  · rintro ⟨q, rfl, rfl⟩
    exact q.size
  · intro h
    let e : X ≃ Fin b × Fin a := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, h])
    have u : Uniform (Setoid.ker fun x => (e x).1) a := by
      simpa only [Fintype.card_fin] using uniform_coordinate e
    let q := ofTest ⟨_, u.anonymous⟩
    have w : q.width = a := width_of _ u
    exact ⟨q, w, Nat.mul_left_cancel u.pos (by rw [← w, q.size, w, h])⟩

theorem cut_exists (h : a ∣ Fintype.card X) : ∃ q : Shape X, q.width = a := by
  obtain ⟨b, e⟩ := h
  obtain ⟨q, hq, _⟩ := cut_iff.mpr e.symm
  exact ⟨q, hq⟩

variable {q r : Shape X}

/-- How many distinct fine answers occur inside this coarse cell? -/
def index (q r : Shape X) (e : Equiv.Perm X) (x : X) : ℕ :=
  ((cell r.rep.val x).image (fun y => Quotient.mk q.rep.val (e.symm y))).card

def Aligned (q r : Shape X) (e : Equiv.Perm X) : Prop :=
  ∀ x y, q.rep.val x y → r.rep.val (e x) (e y)

def Index (q r : Shape X) (a : ℕ) : Prop :=
  ∃ e, Aligned q r e ∧ ∃ x, index q r e x = a

theorem index_count {e : Equiv.Perm X} (h : Aligned q r e) (x : X) :
    q.width * index q r e x = r.width := by
  let f (y : X) := Quotient.mk q.rep.val (e.symm y)
  let s := cell r.rep.val x
  have hm : Set.MapsTo f (↑s) (↑(s.image f)) := fun y hy => mem_image_of_mem _ hy
  change q.width * (s.image f).card = _
  rw [← r.uniform x, mul_comm, card_eq_sum_card_fiberwise hm]
  symm
  apply sum_const_nat
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
  rw [← q.uniform (e.symm y)]
  apply card_equiv e.symm
  intro z
  simp only [mem_filter, s, mem_cell, f, Quotient.eq]
  refine ⟨fun p => q.rep.val.iseqv.symm p.2, fun p => ⟨?_, q.rep.val.iseqv.symm p⟩⟩
  have w := h _ _ p
  rw [e.apply_symm_apply, e.apply_symm_apply] at w
  exact r.rep.val.iseqv.trans (mem_cell.mp hy) w

/-- Align by subdividing each coarse fibre and identifying its subcells
with the fine answers. -/
theorem align (h : q.width * a = r.width) : ∃ e, Aligned q r e := by
  let E : Quotient q.rep.val ≃ Quotient r.rep.val × Fin a :=
    Fintype.equivOfCardEq (by
      apply Nat.mul_left_cancel q.uniform.pos
      rw [← q.uniform.card_quotient, Fintype.card_prod, Fintype.card_fin, mul_comm _ a,
        ← mul_assoc, h, ← r.uniform.card_quotient])
  let F : Fin a × Fin q.width ≃ Fin r.width :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm, h])
  let g := ((E.prodCongr (Equiv.refl (Fin q.width))).trans
    (Equiv.prodAssoc _ _ _)).trans ((Equiv.refl _).prodCongr F)
  let e := q.uniform.chart.trans (g.trans r.uniform.chart.symm)
  have first (x : X) : (r.uniform.chart (e x)).1 = (E (q.uniform.chart x).1).1 :=
    congrArg Prod.fst (r.uniform.chart.apply_symm_apply _)
  refine ⟨e, fun x y p => (r.uniform.chart_rel _ _).mpr ?_⟩
  rw [first, first, (q.uniform.chart_rel x y).mp p]

theorem index_iff : Index q r a ↔ q.width * a = r.width := by
  constructor
  · rintro ⟨e, h, x, rfl⟩
    exact index_count h x
  · intro h
    obtain ⟨e, he⟩ := align h
    let x := Classical.arbitrary X
    exact ⟨e, he, x, Nat.mul_left_cancel q.uniform.pos ((index_count he x).trans h.symm)⟩

theorem index_exists : q.Refines r ↔ ∃ a, Index q r a := by
  constructor
  · rintro ⟨e, he⟩
    let x := Classical.arbitrary X
    exact ⟨_, e, he, x, rfl⟩
  · rintro ⟨a, e, he, _⟩
    exact ⟨e, he⟩

#print axioms cut_iff
#print axioms index_count
#print axioms index_iff

end Shape
end GaloisForLFunctions.HTGeometry.UniformObservations
