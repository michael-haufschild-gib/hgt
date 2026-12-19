import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfLanguages

/-!
# Which losses are indecomposable?

A nontrivial loss which cannot split into independent factors
has one region of uncertainty. It forgets every distinction
there and leaves its complement completely exact. This
recognizes every divisible statement from the order of losses.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

def Indivisible {P : Type*} [PartialOrder P] [OrderBot P] (w : P) :=
  w ≠ ⊥ ∧ ∀ u, Central u w → u = ⊥ ∨ u = w

def Wide {B : Type*} [BooleanAlgebra B] (r : B) := r ≠ ⊥ ∧ ¬ IsAtom r

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem wide : forget r ≠ ⊥ ↔ Wide r := moves

theorem restrict_zero (k : u.Keeps r) : u.restrict r = ⊥ ↔ u.ExactOn r := by
  constructor
  · intro e x l
    have h := (exact_iff.mp e x).eq
    rwa [restrict_on l,inf_eq_left.mpr (k.le.mpr l)] at h
  intro h
  apply exact_iff.mpr
  intro x
  apply cut_kept.mpr
  rw [(h _ inf_le_right).eq]
  exact inf_le_of_left_le inf_le_left

theorem side (h : Indivisible u) (k : u.Keeps r) : u.ExactOn r ∨ u.ExactOn rᶜ := by
  rcases h.2 _ (central_factor.mpr (Factor.restrict k)) with t|t
  · exact .inl ((restrict_zero k).mp t)
  exact .inr (exact_outside.mp (t.ge.trans (restrict_region u r)))

theorem single_support (h : Indivisible u) (n : ¬u.Keeps x) :
    forget (u.doubt x) = u := by
  apply le_antisymm
  · apply weaker.mpr
    intro y k
    apply forget_keeps.mpr
    rcases side h k with t|t
    · exact .inr (t.disjoint _).le_compl_left
    exact .inl ((t.disjoint _).le_compl_left.trans (compl_compl _).le)
  apply exact_outside.mpr
  refine (side h (u.keeps_doubt x)).resolve_left fun t => n (zero.mp ?_)
  simpa only [inf_idem] using (t.disjoint x).eq_bot

theorem subregion (h : (forget r).Factor u) (n : ¬u.Keeps x) : u.doubt x = r := by
  have l := under_forget.mp h.le x
  have k := (section_factor.mp h).2.1 x
  rcases forget_keeps.mp k with a|a
  · exact le_antisymm l a
  exact (n (zero.mp (le_bot_iff.mp ((le_inf l le_rfl).trans
    (le_compl_iff_disjoint_right.mp a).eq_bot.le)))).elim

theorem region_indivisible (h : Wide r) : Indivisible (forget r) := by
  refine ⟨wide.mpr h,fun z t => ?_⟩
  have k := central_factor.mp t
  by_cases q : z = ⊥
  · exact .inl q
  obtain ⟨x,n⟩ := changes q
  right
  apply le_antisymm k.le
  apply movement_order.mpr
  intro y
  have e : (forget r).doubt y ≤ z.doubt x := by
    rw [subregion k n]
    exact forget_doubt _ _
  exact (inf_eq_right.mpr e).ge.trans ((section_factor.mp k).2.2 x y)

theorem indivisible_iff :
    Indivisible u ↔ ∃ r, Wide r ∧ forget r = u := by
  constructor
  · intro h
    obtain ⟨x,n⟩ := changes h.1
    exact ⟨_,wide.mp (uncertain_moves n),single_support h n⟩
  rintro ⟨r,l,rfl⟩
  exact region_indivisible l

end Loss

#print axioms Loss.restrict_zero
#print axioms Loss.side
#print axioms Loss.single_support
#print axioms Loss.subregion
#print axioms Loss.region_indivisible
#print axioms Loss.indivisible_iff

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
