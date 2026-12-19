import GaloisForLFunctions.HTGeometry.Distinctions.MixedStatements

/-!
# The two possible inequalities between mixed readings

An expressible witness can be used under every condition exactly
when the existential readings commute. Going from adaptive witnesses
to one witness is strictly stronger. It forces the two languages to
lose information in disjoint regions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def Uniform (u v : Loss B) := ∀ x, v.must (u.may x) ≤ u.may (v.must x)

def Valid (u v : Loss B) := ∀ x, u.may (v.must x) ≤ v.must (u.may x)

def Permutes (u v : Loss B) := ∀ x, u.may (v.may x) = v.may (u.may x)

theorem Uniform.symm (h : Uniform u v) : Uniform v u := by
  intro x
  have t := h xᶜ
  rw [u.may_compl,v.must_compl,v.must_compl,u.may_compl,compl_le_compl_iff_le] at t
  exact t

theorem Valid.symm (h : Valid u v) : Valid v u := by
  intro x
  have t := h xᶜ
  rw [u.may_compl,v.must_compl,v.must_compl,u.may_compl,compl_le_compl_iff_le] at t
  exact t

theorem Valid.preserves (h : Valid u v) (k : v.Keeps x) : v.Keeps (u.may x) := by
  apply fixed_lower.mpr
  exact le_antisymm (v.below _) ((congrArg u.may k.lower).ge.trans (h x))

theorem Valid.swap_le (h : Valid u v) (x : B) : u.may (v.may x) ≤ v.may (u.may x) :=
  (h.symm.preserves (u.keeps_may x)).le.mpr (v.mono (u.above x))

theorem valid_iff : Valid u v ↔ Permutes u v := by
  refine ⟨fun h x => le_antisymm (h.swap_le x) (h.symm.swap_le x),fun h x => ?_⟩
  have k : v.Keeps (u.may (v.must x)) := by
    rw [Keeps,← h _,(v.keeps_must x).eq]
  exact k.ge.mpr (u.mono (v.below x))

theorem Uniform.propagate (h : Uniform u v) (k : v.must x = ⊥) :
    v.must (u.may x) = ⊥ :=
  le_bot_iff.mp ((h x).trans (by rw [k,u.keeps_bot.eq]))

def agree (x y : B) := x ⊓ y ⊔ xᶜ ⊓ yᶜ

theorem agree_right (x y : B) : agree y x = agree x y := by
  rw [agree,agree,inf_comm y,inf_comm yᶜ]

theorem differ (x y : B) : (agree x y)ᶜ = agree y xᶜ := by
  rw [agree,agree,compl_sup,compl_inf,compl_inf,compl_compl,compl_compl,
    inf_sup_left,inf_sup_right,inf_sup_right,compl_inf_eq_bot,
    compl_inf_eq_bot,bot_sup_eq,sup_bot_eq,sup_comm,inf_comm xᶜ,inf_comm yᶜ]

theorem cover (a : u.must x = ⊥) (k : u.Keeps y) : x ≤ u.may (agree x y) := by
  have e : u.may xᶜ = ⊤ := by rw [may_compl,a,compl_bot]
  rw [agree,alternative,k.restrict,k.neg.restrict,e,top_inf_eq]
  exact cases_le (y := y) (le_sup_of_le_left (inf_le_inf_right _ (u.above x)))
    (le_sup_of_le_right inf_le_right)

theorem Uniform.opposite (h : Uniform u v) (a : u.must x = ⊥) (b : v.must y = ⊥)
    (k : v.Keeps x) (l : u.Keeps y) : Disjoint x y := by
  have first : x ≤ u.may (v.must (agree x y)) :=
    (k.ge.mpr (cover a l)).trans (h _)
  have last : y ≤ (u.may (v.must (agree x y)))ᶜ := by
    rw [← u.must_compl,← v.may_compl,differ]
    exact l.ge.mpr (cover b k.neg)
  exact Disjoint.mono first last disjoint_compl_right

end Loss

#print axioms Loss.Uniform.symm
#print axioms Loss.Valid.symm
#print axioms Loss.valid_iff
#print axioms Loss.Uniform.propagate
#print axioms Loss.differ
#print axioms Loss.cover
#print axioms Loss.Uniform.opposite

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
