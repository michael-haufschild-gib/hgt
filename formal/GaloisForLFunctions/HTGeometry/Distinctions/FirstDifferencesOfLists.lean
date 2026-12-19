import GaloisForLFunctions.HTGeometry.Distinctions.CommonCopiesLower

/-!
# Differences visible throughout the first plateau

Agreement up to order k gives both balance and the gap. The labels
at the minimum are precisely the signed cubes with k+1 directions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap Lists

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m r n : ℕ}
  {x y o : Finset V} {z : Finset V → ℤ}
  {F : Set (Set V) → Prop}

/-- All labelled differences of a complete binary k-body model. -/
def undetected (k : ℕ) (z : Finset V → ℤ) := z ≠ 0 ∧ Quiet probe z (k+1)

omit [DecidableEq V] in
theorem zero_sum (h : Quiet probe z (k+1)) : ∑ x, z x = 0 := by
  have u := h ∅ Set.finite_empty (by rw [Set.ncard_empty];exact Nat.zero_lt_succ k)
  have a : block probe (∅ : Set V) (∅ : Finset V) = Set.univ :=
    Set.eq_univ_of_forall fun _ _ m => m.elim
  by_contra n
  exact u ⟨∅,by simpa only [a,total,Set.mem_univ,ite_true] using n⟩

omit [DecidableEq V] in
theorem alternatives (h : undetected k z) :
    height z = 2^k ∨ 3 * 2^k ≤ 2 * height z := by
  have s : SeparateOn probe (occupied z) := fun _ _ _ _ t => Finset.ext fun i => t i
  have b := Quiet.gap h.2 s h.1
  rw [volume_eq (zero_sum h.2),pow_succ] at b
  omega

omit [DecidableEq V] in
theorem first_iff : z ∈ firsts V (k+1) ↔ undetected k z ∧ height z = 2^k := by
  constructor
  · intro h
    have b := h.2
    rw [volume_eq (zero_sum h.1),pow_succ] at b
    have p := Nat.two_pow_pos k
    refine ⟨⟨?_,h.1⟩,by omega⟩
    intro e
    rw [e] at b
    simp [height,gain] at b
  rintro ⟨⟨_,q⟩,e⟩
  exact ⟨q,by rw [volume_eq (zero_sum q),e,pow_succ,mul_comm]⟩

omit [DecidableEq V] in
theorem units (h : z ∈ firsts V d) : UnitEntries z := by
  obtain ⟨_,_,_,t⟩ := minimum h
  intro x
  by_cases a : z x = 0
  · simp [a]
  exact (t x a).le

/-- The marked differences in the first plateau, after any test of their directions. -/
theorem first_interval (l : 2^k ≤ m) (b : 2*m < 3*2^k) (F : Set (Set V) → Prop) :
    (↑(visible m (fun z => undetected k z ∧ F (diagram z))) : Set (Finset V → ℤ)) =
      survivors (k+1) F := by
  apply Set.ext
  intro z
  rw [Finset.mem_coe, visible_iff]
  constructor
  · rintro ⟨⟨u,f⟩,_,e⟩
    exact ⟨first_iff.mpr ⟨u,(alternatives u).resolve_right (by omega)⟩,f⟩
  rintro ⟨h,f⟩
  obtain ⟨u,e⟩ := first_iff.mp h
  exact ⟨⟨u,f⟩,zero_sum u.2,e.le.trans l⟩

theorem interval (V : Type*) [Fintype V] [DecidableEq V]
    (l : 2^k ≤ m) (b : 2*m < 3*2^k) :
    (↑(visible m (undetected (V := V) k)) : Set (Finset V → ℤ)) = firsts V (k+1) := by
  simpa [survivors] using first_interval l b
    (fun _ : Set (Set V) => True)

#print axioms zero_sum
#print axioms alternatives
#print axioms first_iff
#print axioms units
#print axioms first_interval
#print axioms interval

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
