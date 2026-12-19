import GaloisForLFunctions.HTGeometry.Distinctions.NoIntermediateSize

/-!
# Removing repeated histories without losing any totals

Send all weight in a full observation class to one
representative. Merging histories cannot raise the
variation. No independence or separation assumption
on the input remains.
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


def Equivalent (F : I → Setoid X) (z v : X → ℤ) :=
  ∀ B o, total z (block F B o) = total v (block F B o)

theorem Equivalent.refl (F : I → Setoid X) (z : X → ℤ) : Equivalent F z z := fun _ _ => rfl

theorem Equivalent.trans {u : X → ℤ} (p : Equivalent F z v) (q : Equivalent F v u) :
    Equivalent F z u :=
  fun B o => (p B o).trans (q B o)

theorem Equivalent.detects (p : Equivalent F z v) (B : Set I) : Detects F z B ↔ Detects F v B :=
  exists_congr (fun o => not_congr (congrArg (· = 0) (p B o) |>.to_iff))

theorem Equivalent.quiet (p : Equivalent F z v) (h : Quiet F z d) : Quiet F v d :=
  fun B f l b => h _ f l ((p.detects B).mpr b)

def merge (z : X → ℤ) (x y : X) (u : X) :=
  if u = x then z x + z y else if u = y then 0 else z u

omit [Fintype X] in
theorem change_two (n : x ≠ y) (z : X → ℤ) (u : X) :
    merge z x y u + (if u = y then z y else 0) = z u + (if u = x then z y else 0) := by
  by_cases e : u = x
  · rw [e,merge,if_pos rfl,if_neg n,add_zero,if_pos rfl]
  by_cases f : u = y
  · subst u
    rw [merge,if_neg e,if_pos rfl,if_pos rfl,if_neg e,zero_add,add_zero]
  rw [merge,if_neg e,if_neg f,if_neg f,if_neg e]

theorem merge_totals (n : x ≠ y) (z : X → ℤ) (b : ∀ i, F i x y) :
    Equivalent F z (merge z x y) := by
  intro A o
  let S := block F A o
  have k : x ∈ S ↔ y ∈ S := readable_block (A := Set.univ) (Set.subset_univ _) F o _ _
    (fun i _ => b i)
  let a := if x ∈ S then z y else 0
  have u (i : X) :
      (if i ∈ S then merge z x y i else 0) + (if i = y then a else 0) =
      (if i ∈ S then z i else 0) + (if i = x then a else 0) := by
    by_cases p : i ∈ S
    · rw [if_pos p,if_pos p]
      by_cases h : x ∈ S
      · rw [show a = z y from if_pos h]
        exact change_two n _ _
      have j : i ≠ x := fun e => h (e ▸ p)
      have l : i ≠ y := fun e => h (k.mpr (e ▸ p))
      rw [merge,if_neg j,if_neg l,if_neg l,if_neg j]
    rw [if_neg p,if_neg p]
    by_cases h : x ∈ S
    · rw [if_neg (show i ≠ y from fun e => p (e.symm ▸ k.mp h)),
        if_neg (show i ≠ x from fun e => p (e.symm ▸ h))]
    rw [show a = 0 from if_neg h,ite_self,ite_self]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => u i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem_univ _),if_pos (mem_univ _)] at e
  exact (add_right_cancel e).symm

theorem merge_less (n : x ≠ y) (z : X → ℤ) :
    volume (merge z x y) ≤ volume z := by
  have m (i : X) : (merge z x y i).natAbs + (if i = y then (z y).natAbs else 0) ≤
      (z i).natAbs + (if i = x then (z y).natAbs else 0) := by
    by_cases a : i = x
    · rw [a,merge,if_pos rfl,if_neg n,if_pos rfl,add_zero]
      exact Int.natAbs_add_le _ _
    by_cases b : i = y
    · subst i
      simp [merge,a]
    simp [merge,a,b]
  have e := sum_le_sum (s := univ) (fun i _ => m i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem_univ _),if_pos (mem_univ _)] at e
  unfold volume
  omega

omit [Fintype X] in
theorem merge_fewer (n : x ≠ y) (a : x ∈ occupied z) (b : y ∈ occupied z) :
    occupied (merge z x y) ⊂ occupied z := by
  refine ⟨fun i p => ?_,fun r => r b ?_⟩
  · by_cases e : i = x
    · exact e.symm ▸ a
    intro l
    exact p (by rw [merge,if_neg e,show z i = 0 from l,ite_self])
  rw [merge,if_neg n.symm,if_pos rfl]


#print axioms Equivalent.refl
#print axioms Equivalent.trans
#print axioms Equivalent.detects
#print axioms Equivalent.quiet
#print axioms change_two
#print axioms merge_totals
#print axioms merge_less
#print axioms merge_fewer

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
