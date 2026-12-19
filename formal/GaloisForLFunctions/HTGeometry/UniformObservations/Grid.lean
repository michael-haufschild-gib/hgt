import GaloisForLFunctions.HTGeometry.UniformObservations.Consequence
import GaloisForLFunctions.HTGeometry.UniformObservations.Cuts
import Mathlib.Tactic.IntervalCases

/-!
# Why putting the observations on common labels matters

Rows and columns on two by four points represent each anonymous observation
once, are closed under joint observation and have simultaneous transitive
symmetries. Yet they give three occurrences of the four-by-two reading
where the intrinsic order gives two. All cells and counts are explicit.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Grid

abbrev Points := Fin 2 × Fin 4

def row : Setoid Points := Setoid.ker Prod.fst
def col : Setoid Points := Setoid.ker Prod.snd

def grid : Set (Setoid Points) := {R | R = ⊥ ∨ R = col ∨ R = row ∨ R = ⊤}

theorem size : Fintype.card Points = 8 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem row_uniform : Uniform row 4 := by
  have e := uniform_coordinate (Equiv.refl Points)
  rw [Fintype.card_fin] at e
  exact e

theorem col_uniform : Uniform col 2 := by
  have e := uniform_coordinate (Equiv.prodComm (Fin 2) (Fin 4))
  rw [Fintype.card_fin] at e
  exact e

theorem top_uniform : Uniform (⊤ : Setoid Points) 8 := size ▸ uniform_top Points

theorem transitive (x y : Points) : ∃ e : Equiv.Perm Points, e x = y ∧ Symmetry grid e := by
  let f := Equiv.swap x.1 y.1
  let g := Equiv.swap x.2 y.2
  refine ⟨f.prodCongr g, Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _), ?_⟩
  rintro _ (rfl | rfl | rfl | rfl) a b
  · exact (f.prodCongr g).injective.eq_iff.symm
  · exact g.injective.eq_iff.symm
  · exact f.injective.eq_iff.symm
  · exact Iff.rfl

theorem represents : Represents grid := by
  constructor
  · intro R hr x y
    obtain ⟨e, eq, h⟩ := transitive x y
    exact ⟨e, eq, h _ hr⟩
  · intro R h
    obtain ⟨d, u⟩ := (anonymous_iff _).mp h
    have hd : d ∣ 2^3 := by rw [show 2^3 = (8 : ℕ) from rfl, ← size]; exact u.dvd_card
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases k
    · exact ⟨⊥, Or.inl rfl, u.relabels (uniform_bot Points)⟩
    · exact ⟨col, Or.inr (Or.inl rfl), u.relabels col_uniform⟩
    · exact ⟨row, Or.inr (Or.inr (Or.inl rfl)), u.relabels row_uniform⟩
    · exact ⟨⊤, Or.inr (Or.inr (Or.inr rfl)), u.relabels top_uniform⟩

private def label (i : ℕ) : Setoid Points :=
  if i = 1 then ⊥ else if i = 2 then col else if i = 4 then row else ⊤

private theorem label_eq {R : Setoid Points} {i : ℕ} (hr : R ∈ grid) (u : Uniform R i) :
    R = label i := by
  have width {d : ℕ} (h : Uniform R d) : i = d :=
    (u (0, 0)).symm.trans (h _)
  rcases hr with rfl | rfl | rfl | rfl
  · rw [width (uniform_bot _)]
    rfl
  · rw [width col_uniform]
    rfl
  · rw [width row_uniform]
    rfl
  · rw [width top_uniform]
    rfl

theorem unique {R S : Setoid Points} (hr : R ∈ grid) (hs : S ∈ grid) (e : Relabels R S) :
    R = S := by
  obtain ⟨d, u⟩ := (anonymous_iff R).mp (represents.1 _ hr)
  exact (label_eq hr u).trans (label_eq hs (e.uniform u)).symm

theorem closed : ∀ R ∈ grid, ∀ S ∈ grid, R ⊓ S ∈ grid := by
  have meet : row ⊓ col = ⊥ :=
    le_bot_iff.mp (Setoid.le_def.mpr fun h => Prod.ext h.1 h.2)
  have m : col ⊓ row = ⊥ := (inf_comm _ _).trans meet
  rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) <;>
    simp only [bot_inf_eq, inf_bot_eq, inf_top_eq, top_inf_eq, inf_idem, meet, m] <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

theorem extra_identification : ¬ Exact grid := by
  intro h
  have le := h.lift (R := col) (S := row) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (Or.inl rfl))) ((canRefine_iff col_uniform row_uniform).mpr (by decide))
  have e : (0 : Fin 2) = 1 := Setoid.le_def.mp le (x := (0,0)) (y := (1,0)) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) e

private theorem pair {R : Setoid Points} {a b : ℕ} {x y : Points}
    (e : common grid x y = R) (u : Uniform R a) (ab : a*b = 8) :
    sizes grid x y = (a,b) := by
  rw [sizes, e, u x]
  exact Prod.ext rfl (Nat.mul_left_cancel u.pos (u.card_quotient.symm.trans (size.trans ab.symm)))

theorem report_iff (x y : Points) : sizes grid x y = (4,2) ↔ y ≠ x ∧ row x y := by
  by_cases xy : y = x
  · subst y
    have e : common grid x x = ⊥ := le_bot_iff.mp (sInf_le ⟨Or.inl rfl, rfl⟩)
    rw [pair (a := 1) (b := 8) e (uniform_bot _) rfl]
    simp
  by_cases r : row x y
  · have c : ¬ col x y := fun h => xy (Prod.ext r h).symm
    have e : common grid x y = row := by
      refine le_antisymm (sInf_le ⟨Or.inr (Or.inr (Or.inl rfl)), r⟩) (le_sInf ?_)
      rintro _ ⟨(rfl | rfl | rfl | rfl), h⟩
      · exact (xy (Eq.symm h)).elim
      · exact (c h).elim
      · exact le_rfl
      · exact le_top
    exact iff_of_true (pair e row_uniform rfl) ⟨xy, r⟩
  refine iff_of_false ?_ (fun h => r h.2)
  by_cases c : col x y
  · have e : common grid x y = col := by
      refine le_antisymm (sInf_le ⟨Or.inr (Or.inl rfl), c⟩) (le_sInf ?_)
      rintro _ ⟨(rfl | rfl | rfl | rfl), h⟩
      · exact (xy (Eq.symm h)).elim
      · exact le_rfl
      · exact (r h).elim
      · exact le_top
    rw [pair (b := 4) e col_uniform rfl]
    decide
  · have e : common grid x y = ⊤ := by
      apply top_le_iff.mp
      apply le_sInf
      rintro _ ⟨(rfl | rfl | rfl | rfl), h⟩
      · exact (xy (Eq.symm h)).elim
      · exact (c h).elim
      · exact (r h).elim
      · exact le_top
    rw [pair (b := 1) e top_uniform rfl]
    decide

/-- A strict difference even though all the individual observations are present. -/
theorem mismatch (x : Points) :
    multiplicity grid x 4 2 = 3 ∧ Shape.distribution Points 4 2 = 2 := by
  have eq : (univ.filter fun y => sizes grid x y = (4,2)) = (cell row x).erase x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, report_iff, mem_erase, mem_cell]
  constructor
  · rw [multiplicity, eq, card_erase_of_mem (mem_cell.mpr (row.iseqv.refl _)), row_uniform x]
  · rw [Shape.distribution_eq, size, if_pos rfl]
    exact Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 2)

#print axioms represents
#print axioms unique
#print axioms closed
#print axioms extra_identification
#print axioms mismatch

end GaloisForLFunctions.HTGeometry.UniformObservations.Grid
