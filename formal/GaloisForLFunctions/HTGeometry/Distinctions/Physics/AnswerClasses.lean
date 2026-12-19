import GaloisForLFunctions.HTGeometry.Distinctions.Physics.FirstDifference
import GaloisForLFunctions.HTGeometry.Distinctions.OneErasureOfAnExtremizer

/-!
# From answer agreement to signed joint counts

No choice of yes versus no is required for the first distinguishing
family. If the witness has the least possible replica mass then every
occupied item has unit weight in absolute value and the answer classes
give an exact binary cube.
-/

open scoped Classical

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Contrast

variable {X V : Type*} [DecidableEq V]

/-- Keep only agreement on each question. -/
def reading (row : X → Finset V) (i : V) : Setoid X where
  r x y := i ∈ row x ↔ i ∈ row y
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩

variable [Fintype X] {row : X → Finset V} {z : X → ℤ} {s : Finset V}

private theorem total_yes (row : X → Finset V) (z : X → ℤ) (s : Finset V) :
    total z {x | s ⊆ row x} = tally row z s := by
  apply sum_congr rfl
  intro x _
  by_cases h : s ⊆ row x <;> simp [h]

/-- A minimal detection forces a nonzero all-yes cell. Start at
a detected class and reverse precisely its no answers. -/
theorem essential_tally (h : Essential (reading row) z (s : Set V)) :
    tally row z s ≠ 0 := by
  obtain ⟨o,p⟩ := h.1
  let D := {i : (s : Set V) | i.val ∉ row o}
  obtain ⟨y,m,e⟩ := h.branches.realize (o := o) p (Set.toFinite D)
  have yes (i : V) (a : i ∈ s) : i ∈ row y := by
    have eq := Set.ext_iff.mp e ⟨i,a⟩
    change (¬ (i ∈ row o ↔ i ∈ row y)) ↔ i ∉ row o at eq
    tauto
  have g : block (reading row) (s : Set V) y = {x | s ⊆ row x} := by
    ext x
    exact ⟨fun r i a => (r i a).mp (yes i a),fun r i a => iff_of_true (yes i a) (r a)⟩
  change total z (block (reading row) (s : Set V) y) ≠ 0 at m
  rwa [g,total_yes] at m

/-- Equality of all answer-class sums is equivalent to equality
of joint yes-counts on every subfamily. -/
theorem detects_iff_tally :
    Detects (reading row) z (s : Set V) ↔ ∃ t ⊆ s, tally row z t ≠ 0 := by
  constructor
  · intro h
    obtain ⟨B,u,f,d⟩ := h.reduce
    refine ⟨f.toFinset, fun _ m => u (f.mem_toFinset.mp m), essential_tally ?_⟩
    rwa [f.coe_toFinset]
  rintro ⟨t,u,k⟩
  refine detects_iff.mpr ⟨{x | t ⊆ row x}, ?_, by rwa [total_yes]⟩
  intro o x g
  exact ⟨fun r i a => (g i (u a)).mp (r a),fun r i a => (g i (u a)).mpr (r a)⟩

private theorem support_count (z : X → ℤ) :
    (occupied z).ncard = ∑ x, if z x ≠ 0 then 1 else 0 := by
  have e : occupied z = (↑(univ.filter fun x => z x ≠ 0) : Set X) := by
    ext x
    simp [occupied]
  rw [e, Set.ncard_coe_finset, card_filter]

/-- The minimum mass bound for a least distinguishing family is
saturated only by a tight cube with no multiplicities. -/
theorem tight_at_threshold (bal : SpectralCharacterBalanced z)
    (nz : tally row z s ≠ 0)
    (low : ∀ t : Finset V, t.card < s.card → tally row z t = 0)
    (mass : spectralCharacterPositiveMass z ≤ 2 ^ (s.card - 1)) :
    Tight (reading row) z (s : Set V) ∧ ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  have pos : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact nz ((tally_empty _ _).trans bal)))
  have var : (∑ x, (z x).natAbs) ≤ 2 ^ s.card := by
    rw [variation_balanced bal]
    apply (Nat.mul_le_mul_left 2 mass).trans_eq
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel pos]
  have le (x : X) (_ : x ∈ univ) : (if z x ≠ 0 then 1 else 0) ≤ (z x).natAbs := by
    split_ifs <;> omega
  have tight : Tight (reading row) z (s : Set V) := by
    apply tight_iff.mpr
    rw [Set.ncard_coe_finset, support_count]
    refine ⟨detects_iff_tally.mpr ⟨s, Subset.refl _, nz⟩, s.finite_toSet,
      (sum_le_sum le).trans var, ?_⟩
    intro B f h
    rw [← f.coe_toFinset] at h ⊢
    rw [Set.ncard_coe_finset]
    obtain ⟨t,u,k⟩ := detects_iff_tally.mp h
    exact le_trans (le_of_not_gt fun a => k (low t a)) (card_le_card u)
  refine ⟨tight,?_⟩
  have eq := tight.2.1
  rw [Set.ncard_coe_finset, support_count] at eq
  intro x hx
  change z x ≠ 0 at hx
  by_contra n
  have g := sum_lt_sum le ⟨x,mem_univ _, by rw [if_pos hx]; omega⟩
  exact g.not_ge (var.trans_eq eq.symm)

#print axioms essential_tally
#print axioms detects_iff_tally
#print axioms tight_at_threshold

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
