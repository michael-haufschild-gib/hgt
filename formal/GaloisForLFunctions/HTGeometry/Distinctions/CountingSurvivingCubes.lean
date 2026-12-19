import GaloisForLFunctions.HTGeometry.Distinctions.PointedDifferences

/-!
# The common multiplicity of all unlabelled diagrams

Count marked occupied rows twice. The identity holds after arbitrary
deletions based on the groups of varying sites.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {P Q : Set (Set V)} {A B C : Set V} {i j : V}
  {x y o : Finset V} {z : Finset V → ℤ}
  {D E : Set P} {a b : ℤ}

variable {F : Set (Set V) → Prop}

omit [DecidableEq V] in
theorem finite_survivors (d : ℕ) (F : Set (Set V) → Prop) : (survivors d F).Finite := by
  classical
  apply (Set.finite_range fun r : Atlas d F => (construct r).1.val).subset
  intro z h
  obtain ⟨A,_,t,_⟩ := minimum h.1
  obtain ⟨x,k⟩ := t.nonempty
  let y : Based d F := ⟨⟨z,h⟩,⟨x,k⟩⟩
  exact ⟨read y,congrArg (fun r : Based d F => r.1.val) (construct_read y)⟩

omit [DecidableEq V] in
theorem marked_count (d : ℕ) (F : Set (Set V) → Prop) :
    (survivors d F).ncard * 2^d = (allowed d F).ncard * (2^Fintype.card V * 2) := by
  classical
  letI := (finite_survivors d F).fintype
  have l : Nat.card (Based d F) = (survivors d F).ncard * 2^d := by
    rw [Based,Nat.card_sigma]
    have u (x : survivors d F) : Nat.card (occupied x.val) = 2^d :=
      (Nat.card_coe_set_eq _).trans (locations x.property.1)
    simp only [u,sum_const,card_univ,smul_eq_mul]
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [← l,← Nat.card_congr (chart d F),Atlas,Nat.card_prod,Nat.card_prod,
    Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_finset,
    Nat.card_eq_fintype_card,Fintype.card_bool]

omit [DecidableEq V] in
theorem survivor_count (F : Set (Set V) → Prop) (h : d ≤ Fintype.card V) :
    (survivors d F).ncard = (allowed d F).ncard * (2^(Fintype.card V - d) * 2) := by
  apply Nat.mul_right_cancel (Nat.two_pow_pos d)
  rw [marked_count, mul_assoc, mul_right_comm _ 2 (2^d), ← pow_add,Nat.sub_add_cancel h]

omit [DecidableEq V] in
theorem count_all (h : d ≤ Fintype.card V) :
    (firsts V d).ncard = (arrangements V d).ncard * (2^(Fintype.card V - d) * 2) := by
  simpa [survivors,allowed] using survivor_count (fun _ => True) h

theorem finite_firsts (V : Type*) [Fintype V] (d : ℕ) : (firsts V d).Finite := by
  simpa [survivors] using finite_survivors d (fun _ : Set (Set V) => True)

#print axioms finite_survivors
#print axioms marked_count
#print axioms survivor_count
#print axioms count_all
#print axioms finite_firsts

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
