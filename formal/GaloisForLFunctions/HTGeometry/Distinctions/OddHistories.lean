import GaloisForLFunctions.HTGeometry.Distinctions.SignsAndVariation

/-!
# The odd part of a small integer difference

Every detected cell at the minimum order has total
plus or minus one. Reducing modulo two preserves the
minimum order. The gap for parity tests then forces
exactly one odd history per cell.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


def residue (z : X → ℤ) : X → ZMod 2 := fun x => z x

omit [Fintype X] in
theorem resid_sub (z : X → ℤ) : occupied (residue z) ⊆ occupied z :=
  fun x h e => h (by rw [residue,show z x = 0 from e,Int.cast_zero])

theorem residue_total (z : X → ℤ) (C : Set X) :
    total (residue z) C = ((total z C : ℤ) : ZMod 2) := by
  refine Eq.trans ?_ (map_sum (Int.castAddHom (ZMod 2)) (fun x => if x ∈ C then z x else 0) univ).symm
  apply sum_congr rfl
  intro x _
  by_cases p : x ∈ C
  · rw [if_pos p,if_pos p]; rfl
  rw [if_neg p,if_neg p,map_zero]

theorem lift_detection (h : Detects F (residue z) B) : Detects F z B := by
  obtain ⟨x,p⟩ := h
  exact ⟨x,fun e => p (by rw [residue_total,e,Int.cast_zero])⟩

theorem reduce_quiet (h : Quiet F z d) : Quiet F (residue z) d :=
  fun _ p q g => h _ p q (lift_detection g)

theorem cost (h : Exact F z A) (o : X) :
    2 ^ A.ncard * (total z (block F A o)).natAbs ≤ volume z := by
  have g := sum_nonneg (s := univ) (fun x _ => free z (predict F z A o) x)
  rw [bill_total h] at g
  omega

theorem unit (h : Exact F z A) (s : small z A.ncard)
    (b : total z (block F A o) ≠ 0) : (total z (block F A o)).natAbs = 1 := by
  by_contra l
  have k : 2 ≤ (total z (block F A o)).natAbs := by omega
  have g := (Nat.mul_le_mul_left _ k).trans (cost h o)
  unfold small at s
  omega

theorem reduce_exact (h : Exact F z A) (s : small z A.ncard) : Exact F (residue z) A := by
  obtain ⟨o,k⟩ := h.2.2
  have q := unit h s k
  refine ⟨h.1,reduce_quiet h.2.1,o,?_⟩
  rw [residue_total]
  intro t
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp t
  change (2 : ℤ) ∣ _ at g
  omega

theorem reduced_cube (h : Exact F z A) (s : small z A.ncard)
    (p : SeparateOn F (occupied z)) : Tight F (residue z) A := by
  have l := reduce_exact h s
  apply l.tight
  have g := l.essential.populated
  obtain ⟨x,a⟩ := g
  have k := parity_gap _ l.2.1 (p.subset (resid_sub _)) ⟨x,a.1⟩
  have n := (Set.ncard_le_ncard (resid_sub z)).trans (volume_size z)
  unfold small at s
  omega

theorem exact_on_cube (t : Tight F (residue z) A) (h : Quiet F z A.ncard) :
    Exact F z A := ⟨t.1.finite,h,lift_detection t.1.1⟩

theorem odd_cell (t : Tight F (residue z) A) (b : o ∈ occupied (residue z)) :
    total z (block F A o) ≠ 0 := by
  have q := total_isolated (w := residue z) (C := block F A o) (x := o)
    (fun i _ => (F i).refl _) (fun y p k => t.separated b p k)
  rw [residue_total] at q
  exact fun e => b (by rw [← q,e,Int.cast_zero])

theorem cost_on_cube (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (h : Quiet F z A.ncard) (s : small z A.ncard) :
    ∑ x, bill z (predict F z A o) x = (volume z : ℤ) - (2 ^ A.ncard : ℕ) := by
  have p := exact_on_cube t h
  rw [bill_total p,unit p s (odd_cell t b),mul_one]


#print axioms resid_sub
#print axioms residue_total
#print axioms lift_detection
#print axioms reduce_quiet
#print axioms cost
#print axioms unit
#print axioms reduce_exact
#print axioms reduced_cube
#print axioms exact_on_cube
#print axioms odd_cell
#print axioms cost_on_cube

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
