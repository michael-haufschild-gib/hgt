import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Positivity
import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Crossing

/-!
# Original label-indexed overlap measurements

The signature test remains necessary even when every output has a common
label across all queries and zero entries are visible. For two-point profiles
the same criterion already suffices for the single scalar total per pair.
-/

open scoped Classical NNReal
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction

open _root_.HTGeometry Statements Tests

variable {X Y : Type*} [Fintype X] [DecidableEq Y] {H : Set (X → ℝ)}

/-- Equality of the original overlap defects on every allowed pair and output. -/
def SameDefects (H : Set (X → ℝ)) (f g : X → Y) : Prop :=
  ∀ u ∈ H, ∀ v ∈ H, ∀ k, finiteOverlapDefect u v f k = finiteOverlapDefect u v g k

theorem from_defects (h : SeparatesRegions H) {f g : X → Y} (e : SameDefects H f g) :
    read f = read g := by
  have eq : table H f = table H g := by
    funext k a b
    exact e _ a.property _ b.property k
  apply identify H h
  rw [record, record, eq]

/-- A failed signature test produces an exact ambiguity even before forgetting labels. -/
theorem labelled_iff :
    (∀ f g : X → Option X, SameDefects H f g → read f = read g) ↔ SeparatesRegions H := by
  refine ⟨?_, fun h _ _ e => from_defects h e⟩
  intro h s t hs e
  apply merge_injective_on_regions hs
  apply h
  intro u hu v hv k
  let a : H := ⟨u, hu⟩
  let b : H := ⟨v, hv⟩
  change table H (merge s) k a b = table H (merge t) k a b
  cases k with
  | none => exact congrFun (congrFun e a) b
  | some z => rw [merge_outside, merge_outside]

namespace Edges

variable [DecidableEq X] {G : SimpleGraph X}

omit [Fintype X] in
/-- A graph profile is positive on both endpoints and vanishes elsewhere. -/
theorem profile_unit {a b : X} (h : G.Adj a b) (x : X) :
    profile a b x = if x = a ∨ x = b then 1 else 0 := by
  by_cases e : x = a
  · simp [profile, count, hit, e, h.ne]
  by_cases k : x = b <;> simp [profile, count, hit, k, e, h.ne.symm]

omit [Fintype X] in
theorem profile_nonnegative (u : X → ℝ) (h : u ∈ profiles G) : ∀ x, 0 ≤ u x := by
  obtain ⟨a, b, _, rfl⟩ := h
  exact fun _ => Nat.cast_nonneg _

theorem totals_on_profiles [Fintype Y] {Z : Type*} [Fintype Z] [DecidableEq Z]
    {f : X → Y} {g : X → Z} :
    SameTotals G f g ↔ ∀ u ∈ profiles G, ∀ v ∈ profiles G,
      finiteOverlapDefectMass u v f = finiteOverlapDefectMass u v g := by
  constructor
  · rintro e _ ⟨a, b, p, rfl⟩ _ ⟨c, d, q, rfl⟩
    exact e a b c d p q
  exact fun e a b c d p q => e _ ⟨a, b, p, rfl⟩ _ ⟨c, d, q, rfl⟩

end Edges

omit [Fintype X] in
/-- The four-cell witness uses the same profiles, normalized to total mass one. -/
theorem pair_is_edge [DecidableEq X] (a b x : X) :
    2 * (Consensus.pair a b x : ℝ) = Edges.profile a b x := by
  by_cases p : x = a
  · subst a
    by_cases q : x = b
    · subst b
      norm_num [Consensus.pair, Edges.profile, Edges.count, Edges.hit]
    norm_num [Consensus.pair, Edges.profile, Edges.count, Edges.hit, q]
  by_cases q : x = b
  · subst b
    norm_num [Consensus.pair, Edges.profile, Edges.count, Edges.hit, p]
  norm_num [Consensus.pair, Edges.profile, Edges.count, Edges.hit, p, q]

/-- The gain over direct agreement is precisely the measured total defect. -/
theorem capacity [Fintype Y] (f : X → Y) (u v : X → ℝ≥0) :
    (nnObserverCapacity u v f : ℝ) =
      finiteOverlapDefectMass (fun x => (u x : ℝ)) (fun x => (v x : ℝ)) f +
      ∑ x, min (u x : ℝ) (v x : ℝ) := by
  unfold finiteOverlapDefectMass finiteOverlapDefect
  rw [Finset.sum_sub_distrib, ← finiteSignedCharge_eq_sum_fiberMass]
  unfold finiteSignedCharge finiteProfileMeet
  rw [sub_add_cancel]
  simp only [nnObserverCapacity, NNReal.coe_sum, NNReal.coe_min, nnFiberMass_coe]

#print axioms pair_is_edge
#print axioms capacity
#print axioms labelled_iff
#print axioms from_defects
#print axioms Edges.totals_on_profiles

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction
