import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic

/-! Averaging over a finite group kills its first and second rational cohomology. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits groupCohomology

variable {G : Type} [Group G] [Fintype G]

theorem isZero_groupCohomology_trivial_rat_one :
    IsZero (H1 (Rep.trivial ℤ G ℚ)) := by
  letI : Subsingleton (Additive G →+ ℚ) := ⟨fun f h => by
    have hz (j : Additive G →+ ℚ) (g : Additive G) : j g = 0 := by
      have hmul : addOrderOf g • j g = 0 := by
        rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
      exact (smul_eq_zero.1 hmul).resolve_left (addOrderOf_pos g).ne'
    apply AddMonoidHom.ext
    intro g
    rw [hz f g, hz h g]⟩
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Additive G →+ ℚ))).of_iso
    (H1IsoOfIsTrivial _)

theorem isZero_groupCohomology_trivial_rat_two :
    IsZero (H2 (Rep.trivial ℤ G ℚ)) := by
  let A := Rep.trivial ℤ G ℚ
  have hz (x : H2 A) : x = 0 := by
    refine H2_induction_on x fun c => ?_
    rw [H2π_eq_zero_iff]
    let b (g : G) : ℚ := (∑ j : G, c (g, j)) / Fintype.card G
    refine ⟨b, ?_⟩
    funext p
    obtain ⟨g, h⟩ := p
    have hperm : ∑ j : G, c (g, h * j) = ∑ j : G, c (g, j) :=
      Fintype.sum_equiv (Equiv.mulLeft h) (fun j => c (g, h * j)) (fun j => c (g, j))
        (fun _ => rfl)
    have hs : ∑ j : G, (c (g * h, j) + c (g, h)) = ∑ j : G, (c (h, j) + c (g, h * j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (mem_cocycles₂_iff c).1 c.2 g h j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hperm] at hs
    change b h - b (g * h) + b g = c (g, h)
    unfold b
    rw [← sub_div, ← add_div]
    apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℚ) ≠ 0)).2
    linarith
  letI : Subsingleton (H2 A) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.isZero_groupCohomology_trivial_rat_two
