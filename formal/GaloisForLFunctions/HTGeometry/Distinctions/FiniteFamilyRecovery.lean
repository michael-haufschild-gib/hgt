import Mathlib.Data.Set.Finite.Basic
import GaloisForLFunctions.HTGeometry.Distinctions.PolarGeometry

/-!
# Where loss is locally unavoidable

A region lies in the completed support iff every nonzero
part has a smaller nonzero statement on which the lower
answer is false. This gives a simultaneous refinement test.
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

theorem covered_by_doubt (n : u.must x = ⊥) : x ≤ u.doubt x := by
  rw [doubt_lower,n,compl_bot,inf_top_eq]
  exact u.above _

theorem erased_below (n : u.must x = ⊥) : principal x ≤ extent u :=
  le_iSup_of_le x (principal_le_principal.mpr (covered_by_doubt n))

theorem exact_below : u.ExactOn x ↔ Disjoint (principal x) (extent u) := by
  simp only [extent,disjoint_iSup_iff,disjoint,exact_on]

theorem smaller (k : principal x ≤ extent u) (n : x ≠ ⊥) :
    ∃ y : B, y ≠ ⊥ ∧ y ≤ x ∧ u.must y = ⊥ := by
  by_contra t
  have a : u.ExactOn x := by
    intro z l
    apply fixed_lower.mpr
    refine le_antisymm (u.below _) (without.mpr ?_)
    by_contra m
    exact t ⟨_,m,inf_le_left.trans l,by
      rw [conjunction,(u.keeps_must z).neg.lower,inf_compl_eq_bot]⟩
  exact n (zero_iff.mp ((exact_below.mp a).eq_bot_of_le k))

theorem local_test :
    P ≤ extent u ↔ ∀ x, principal x ≤ P → x ≠ ⊥ →
      ∃ y : B, y ≠ ⊥ ∧ y ≤ x ∧ u.must y = ⊥ := by
  refine ⟨fun h _ l => smaller (l.trans h),fun h => without.mpr ?_⟩
  by_contra t
  obtain ⟨x,n,l⟩ := contains t
  obtain ⟨y,m,a,b⟩ := h x (l.trans inf_le_left) n
  exact m (zero_iff.mp (bot_unique ((le_inf (erased_below b)
    ((principal_le_principal.mpr a).trans (l.trans inf_le_right))).trans inf_compl_eq_bot.le)))

def common (S : Set (Loss B)) : DedekindCut B := ⨅ u ∈ S, extent u

theorem common_le (a : u ∈ S) : common S ≤ extent u :=
  iInf₂_le (f := fun v (_ : v ∈ S) => extent v) u a

theorem below_common : P ≤ common S ↔ ∀ u ∈ S, P ≤ extent u := le_iInf₂_iff

theorem recover_zero (h : common S = ⊥) : Recovers S := by
  apply recovery_iff.mpr
  intro x k
  exact zero_iff.mp (bot_unique ((below_common.mpr fun u a => erased_below (k u a)).trans h.le))

theorem refine_finite (h : S.Finite) (n : x ≠ ⊥) (t : principal x ≤ common S) :
    ∃ y : B, y ≠ ⊥ ∧ y ≤ x ∧ ∀ u ∈ S, u.must y = ⊥ := by
  induction S,h using Set.Finite.induction_on generalizing x with
  | empty => exact ⟨x,n,le_rfl,fun u a => (Set.notMem_empty u a).elim⟩
  | @insert u S _ _ ih =>
    obtain ⟨y,m,l,k⟩ := smaller ((below_common.mp t) u (.inl rfl)) n
    have p : principal y ≤ common S := below_common.mpr fun v a =>
      (principal_le_principal.mpr l).trans ((below_common.mp t) v (.inr a))
    obtain ⟨z,q,b,g⟩ := ih m p
    refine ⟨z,q,b.trans l,?_⟩
    rintro v (rfl|a)
    · exact bot_unique ((lower_mono _ b).trans k.le)
    exact g v a

theorem finite_recovery (h : S.Finite) : Recovers S ↔ common S = ⊥ := by
  refine ⟨fun k => ?_,recover_zero⟩
  by_contra n
  obtain ⟨x,t,w⟩ := contains n
  obtain ⟨y,m,_,a⟩ := refine_finite h t w
  exact m (recovery_iff.mp k _ a)

#print axioms erased_below
#print axioms exact_below
#print axioms smaller
#print axioms local_test
#print axioms recover_zero
#print axioms refine_finite
#print axioms finite_recovery

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
