import GaloisForLFunctions.HTGeometry.Distinctions.Physics.InteractionFamilies

/-!
# Testing an interaction in every background

Copies can be sent through any map on configurations. Sending the
alternating history on a face through union with a background gives a
mixed finite difference of the energy. The same number of copies works
for every background.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {X Y V : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq V]

/-- Combine signed multiplicities of items that give the same output. -/
def send (f : X → Y) (z : X → ℤ) (y : Y) : ℤ :=
  ∑ x ∈ univ.filter (fun x => f x = y), z x

theorem send_realizes (f : X → Y) {z : X → ℤ} {m : ℕ}
    (h : SpectralCharacterReplicaRealizes m z) :
    SpectralCharacterReplicaRealizes m (send f z) := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  refine ⟨fun y => ∑ x ∈ univ.filter (fun x => f x = y), p x,
    fun y => ∑ x ∈ univ.filter (fun x => f x = y), q x,
    (sum_fiberwise univ f p).trans hp,(sum_fiberwise univ f q).trans hq,?_⟩
  intro y
  simp only [send,e,sum_sub_distrib,Nat.cast_sum]

theorem send_detuning (f : X → Y) (z : X → ℤ) (E : Y → ℝ) :
    finiteTorusCharacterDetuning (send f z) E =
      finiteTorusCharacterDetuning z (E ∘ f) := by
  unfold finiteTorusCharacterDetuning
  rw [← sum_fiberwise univ f (fun x => (z x : ℝ) * (E ∘ f) x)]
  apply sum_congr rfl
  intro y _
  rw [send, Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro x h
  rw [Function.comp_apply,(mem_filter.mp h).2]

theorem send_tally (f : X → Y) (row : Y → Finset V) (z : X → ℤ) (s : Finset V) :
    tally row (send f z) s = tally (row ∘ f) z s := by
  unfold tally
  rw [← sum_fiberwise univ f (fun x => if s ⊆ (row ∘ f) x then z x else 0)]
  apply sum_congr rfl
  intro y _
  unfold send
  by_cases a : s ⊆ row y
  · rw [if_pos a]
    apply sum_congr rfl
    intro x h
    rw [Function.comp_apply,(mem_filter.mp h).2,if_pos a]
  rw [if_neg a]
  symm
  apply sum_eq_zero
  intro x h
  rw [Function.comp_apply,(mem_filter.mp h).2,if_neg a]

variable [Fintype V]

/-- The active face s is tested with all positions of b fixed at yes. -/
def translated (s b : Finset V) : Finset V → ℤ :=
  send (fun x => x ∪ b) (contrast s)

theorem translated_realizes {s : Finset V} {m : ℕ} (hs : Visible m s) (b : Finset V) :
    SpectralCharacterReplicaRealizes m (translated s b) :=
  send_realizes _ (contrast_realizes hs)

/-- A translated cube sees precisely those terms whose unfixed part
is its entire active face. -/
theorem translated_tally (s b t : Finset V) :
    tally id (translated s b) t =
      if t \ b = s then (-1 : ℤ) ^ s.card else 0 := by
  rw [translated,send_tally,← tally_contrast]
  apply sum_congr rfl
  intro x _
  have e : t ⊆ x ∪ b ↔ t \ b ⊆ x := by
    constructor
    · intro h i m
      have a := mem_sdiff.mp m
      exact (mem_union.mp (h a.1)).resolve_right a.2
    intro h i m
    by_cases a : i ∈ b
    · exact mem_union.mpr (.inr a)
    exact mem_union.mpr (.inl (h (mem_sdiff.mpr ⟨m,a⟩)))
  by_cases h : t \ b ⊆ x
  · exact (if_pos (e.mpr h)).trans (if_pos h).symm
  exact (if_neg (mt e.mp h)).trans (if_neg h).symm

/-- Value of a mixed finite difference in a background b. -/
def difference (E : Finset V → ℝ) (s b : Finset V) : ℝ :=
  ∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card * E (x ∪ b)

theorem translated_detuning (E : Finset V → ℝ) (s b : Finset V) :
    finiteTorusCharacterDetuning (translated s b) E = difference E s b := by
  rw [translated,send_detuning,finiteTorusCharacterDetuning]
  rw [← sum_subset (subset_univ s.powerset) (f := fun x =>
    (contrast s x : ℝ) * (E ∘ fun y => y ∪ b) x) (by
      intro x _ h
      have u : ¬ x ⊆ s := fun a => h (mem_powerset.mpr a)
      simp [contrast, u])]
  apply sum_congr rfl
  intro x h
  simp [contrast,mem_powerset.mp h]

theorem origin_detuning (E : Finset V → ℝ) (s : Finset V) :
    finiteTorusCharacterDetuning (contrast s) E = difference E s ∅ := by
  rw [← translated_detuning,translated,send_detuning]
  simp only [union_empty, Function.comp_def]

theorem translated_detects (E : Finset V → ℝ) {s : Finset V} {m : ℕ}
    (hs : Visible m s) (b : Finset V) :
    ResolvedReplicaDetects E m (translated s b) ↔ difference E s b = 0 := by
  rw [ResolvedReplicaDetects,and_iff_right (translated_realizes hs b),translated_detuning]

omit [Fintype V] in
/-- Splitting a cube on one coordinate expresses its signal as the
difference between two signals of smaller cubes. -/
theorem difference_insert (E : Finset V → ℝ) {i : V} {s : Finset V} (h : i ∉ s)
    (b : Finset V) :
    difference E (insert i s) b = difference E s b - difference E s (insert i b) := by
  unfold difference
  rw [sum_powerset_insert h, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro x hx
  have ix : i ∉ x := fun k => h (mem_powerset.mp hx k)
  rw [card_insert_of_notMem ix,pow_succ,insert_union,union_insert]
  simp

omit [Fintype V] in
/-- Vanishing throughout all backgrounds propagates to supersets. -/
theorem difference_above {E : Finset V → ℝ} {s t : Finset V} (h : s ⊆ t)
    (zero : ∀ b, difference E s b = 0) : ∀ b, difference E t b = 0 := by
  revert h
  refine Finset.strongInductionOn t (p := fun u => s ⊆ u → ∀ b, difference E u b = 0) ?_
  intro t ih h
  by_cases e : t ⊆ s
  · rwa [Subset.antisymm e h]
  obtain ⟨i,a,n⟩ := not_subset.mp e
  have z := ih _ (erase_ssubset a) (subset_erase.mpr ⟨h,n⟩)
  intro b
  rw [← insert_erase a, difference_insert _ (notMem_erase _ _), z, z, sub_self]

#print axioms send_realizes
#print axioms send_tally
#print axioms translated_tally
#print axioms translated_detects
#print axioms difference_insert
#print axioms difference_above

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
