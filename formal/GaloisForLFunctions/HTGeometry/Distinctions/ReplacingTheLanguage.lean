import GaloisForLFunctions.HTGeometry.Distinctions.CommonUncertainty

/-!
# Changing the language without changing the uncertainty support

Any part of the support may be enlarged to a retained region
inside the same support. On that region replacement by any
other loss of full local support leaves the global support fixed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)}

theorem extent_union (h : u.Apart v) : extent h.combine = extent u ⊔ extent v := by
  refine le_antisymm (from_above.mpr fun s t => ?_)
    (sup_le (extent_mono h.left.le) (extent_mono h.right.le))
  rw [extent_below,h.order,← extent_below,← extent_below]
  exact ⟨le_sup_left.trans t,le_sup_right.trans t⟩

theorem within_may (l : principal x ≤ extent u) : principal (u.may x) ≤ extent u := by
  rw [range,prime_sup]
  exact sup_le l (le_iSup (fun z : B => principal (u.doubt z)) x)

theorem replace_inside (k : u.Keeps r) (l : principal r ≤ extent u)
    (e : extent v = principal r) :
    ∃ w : Loss B, extent w = extent u ∧ ∀ x ≤ r, w.Keeps x ↔ v.Keeps x := by
  have a := confined (extent_below.mp e.le) (u.restrict_region rᶜ) disjoint_compl_right
  refine ⟨a.combine,?_,fun x h => ?_⟩
  · rw [extent_union,e]
    refine le_antisymm (sup_le l (extent_mono (u.restrict_le _))) ?_
    have t := extent_union (u.restrict_apart r)
    change extent (u.retain r) = _ at t
    rw [retain_same.mpr k] at t
    exact t.le.trans (sup_le_sup (extent_below.mpr (u.restrict_region r)) le_rfl)
  apply common_keeps.trans
  have b := weaker.mp (u.restrict_region rᶜ) x
    (forget_keeps.mpr (.inr (compl_le_compl h)))
  exact and_iff_left b

theorem discard_inside (t : x < r) (l : principal r ≤ extent u) (k : x ≠ ⊥) :
    ∃ v : Loss B, extent v = extent u ∧ v.must x = ⊥ := by
  have a := t.le.trans (u.above _)
  have n : ¬u.may r ≤ x := fun b => t.not_ge ((u.above _).trans b)
  have d : Wide (u.may r) :=
    ⟨fun e => k (bot_unique (a.trans e.le)),fun g => n ((g.le_iff_eq k).mp a).ge⟩
  obtain ⟨v,c,f⟩ := replace_inside (u.keeps_may _) (within_may l) (extent_forget d)
  refine ⟨v,c,?_⟩
  have b := (f _ ((v.below x).trans a)).mp (v.keeps_must _)
  have h := (forget_keeps.mp b).resolve_left (fun g => n (g.trans (v.below x)))
  exact (le_compl_iff_disjoint_right.mp h).eq_bot_of_ge ((v.below x).trans a)

theorem full_split (l : y ≤ r) (a : Wide y) (b : Wide (r ⊓ yᶜ)) :
    extent ((forget r).retain y) = principal r := by
  have s : forget y ≤ (forget r).retain y :=
    retain_greatest.mpr ⟨forget_mono l,forget_keeps.mpr (.inl le_rfl)⟩
  have t : forget (r ⊓ yᶜ) ≤ (forget r).retain y :=
    retain_greatest.mpr ⟨forget_mono inf_le_left,forget_keeps.mpr (.inr inf_le_right)⟩
  refine le_antisymm (extent_below.mpr (retain_le _ _)) ?_
  have e := split_at r y
  rw [inf_eq_right.mpr l] at e
  exact (congrArg principal e).ge.trans ((prime_sup _ _).le.trans
    (sup_le ((extent_forget a).ge.trans (extent_mono s))
      ((extent_forget b).ge.trans (extent_mono t))))

#print axioms extent_union
#print axioms within_may
#print axioms replace_inside
#print axioms discard_inside
#print axioms full_split

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
