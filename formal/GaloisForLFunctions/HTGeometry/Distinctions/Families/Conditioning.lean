import GaloisForLFunctions.HTGeometry.Distinctions.Families.OppositeIntersections

/-!
# What it costs to exceed half after a negative answer

If two columns occur at most half the time, fixing one of them absent
cannot make the other strictly abundant at a loss of two or less.
More generally an excess of r costs at least 2r+1 collisions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {x y : I}

/-- The column occurs in at most half the rows. -/
def Weak (C : Set (Set I)) (x : I) := frequency C x ≤ (negative C x).ncard

theorem UnionClosed.negative_column (u : UnionClosed C) (x : I) :
    UnionClosed (negative C x) :=
  fun S s T t => ⟨u S s.1 T t.1,fun v => v.elim s.2 t.2⟩

private theorem pay {a b c d l r g : ℕ} (prod : b * c ≤ (a + l) * d)
    (da : d ≤ a) (p : 0 < r) (v : a + r ≤ b) (w : d + (r + g) ≤ c) :
    2 * r + g < l := by
  by_contra n
  have t := ((Nat.mul_le_mul v w).trans prod).trans (Nat.mul_le_mul_right d
    (show a + l ≤ a + (2 * r + g) by omega))
  have h := Nat.mul_le_mul_right (r + g) da
  have m := Nat.mul_pos p (show 0 < r + g by omega)
  rw [Nat.add_mul,Nat.mul_add a d,Nat.mul_add r d,Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at t
  rw [Nat.mul_comm d (r + g),Nat.add_mul] at h
  omega

variable [Finite I]

theorem weak_iff : Weak C x ↔ 2 * frequency C x ≤ C.ncard := by
  have e := frequency_add_negative C x
  unfold Weak
  omega

omit [Finite I] in
theorem bothNo_symm (C : Set (Set I)) (x y : I) : bothNo C x y = bothNo C y x :=
  Set.ext fun _ => ⟨fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩,fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩⟩

omit [Finite I] in
theorem bothYes_symm (C : Set (Set I)) (x y : I) : bothYes C x y = bothYes C y x :=
  Set.ext fun _ => ⟨fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩,fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩⟩

theorem split_no (C : Set (Set I)) (x y : I) :
    (opposite C x y).ncard + (bothNo C x y).ncard = (negative C x).ncard :=
  frequency_add_negative (negative C x) y

theorem split_yes (C : Set (Set I)) (x y : I) :
    (bothYes C x y).ncard + (opposite C y x).ncard = frequency C x := by
  have e : negative (affirmative C x) y = opposite C y x := Set.ext fun _ =>
    ⟨fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩,fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩⟩
  rw [← e]
  exact frequency_add_negative (affirmative C x) y

/-- The loss must pay for twice the new excess, the old shortfall and
at least one more collision. -/
theorem rise_cost (u : UnionClosed C) (e : ∅ ∈ C) (v : Weak C x) (w : Weak C y)
    {r : ℕ} (p : 0 < r)
    (b : (negative (negative C x) y).ncard + r ≤ frequency (negative C x) y) :
    2 * r + ((negative C y).ncard - frequency C y) < meetLoss C x y := by
  have a := split_yes C x y
  have d := split_no C x y
  have f := split_yes C y x
  have g := split_no C y x
  rw [bothYes_symm] at f
  rw [bothNo_symm] at g
  unfold Weak at v w
  change (bothNo C x y).ncard + r ≤ (opposite C x y).ncard at b
  exact pay (compressed_product u e x y) (by omega) p b (by omega)

theorem weak_after_no (u : UnionClosed C) (e : ∅ ∈ C) (v : Weak C x) (w : Weak C y)
    (l : meetLoss C x y ≤ 2 + ((negative C y).ncard - frequency C y)) :
    Weak (negative C x) y :=
  le_of_not_gt fun a => l.not_gt (rise_cost u e v w (r := 1) (by decide) a)

/-- The bound independent of the current shortfall can be iterated. -/
theorem weak_after_two (u : UnionClosed C) (e : ∅ ∈ C) (v : Weak C x) (w : Weak C y)
    (l : meetLoss C x y ≤ 2) : Weak (negative C x) y :=
  weak_after_no u e v w (by omega)

#print axioms UnionClosed.negative_column
#print axioms weak_iff
#print axioms bothNo_symm
#print axioms bothYes_symm
#print axioms split_no
#print axioms split_yes
#print axioms rise_cost
#print axioms weak_after_no
#print axioms weak_after_two

end GaloisForLFunctions.HTGeometry.Distinctions.Families
