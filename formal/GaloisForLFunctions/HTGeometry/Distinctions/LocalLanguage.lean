import GaloisForLFunctions.HTGeometry.Distinctions.ForgetRegion

/-!
# Restricting a loss to a retained region

Restrict a language to the inside of one retained statement
and keep everything on its complement. A minimal loss cannot
split in this way, so one side of every retained statement
must be completely exact.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def localize (u : Loss B) (r x : B) := x ⊔ u.may (x ⊓ r)

theorem local_fix (k : u.Keeps r) : localize u r x = x ↔ u.Keeps (x ⊓ r) := by
  constructor
  · intro h
    exact fixed.mpr (le_inf (le_sup_right.trans h.le) (k.le.mpr inf_le_right))
  intro h
  rw [localize,h.eq,sup_inf_self]

theorem local_law (k : u.Keeps r) : Language (localize u r) := by
  refine ⟨fun _ => le_sup_left,fun _ _ h =>
    sup_le_sup h (u.mono (inf_le_inf_right r h)),?_,?_⟩
  · intro x
    apply (local_fix k).mpr
    have e : localize u r x ⊓ r = u.may (x ⊓ r) := by
      rw [localize,inf_sup_right,inf_eq_left.mpr (k.le.mpr inf_le_right),
        sup_eq_right.mpr (u.above _)]
    rw [e]
    exact u.keeps_may _
  intro x a
  have t := ((local_fix k).mp a).neg.meet k
  rw [compl_inf,inf_sup_right,compl_inf_eq_bot,sup_bot_eq] at t
  exact (local_fix k).mpr t

def Keeps.within (k : u.Keeps r) : Loss B := ⟨_,local_law k⟩

theorem Keeps.within_keeps (k : u.Keeps r) : k.within.Keeps x ↔ u.Keeps (x ⊓ r) :=
  local_fix k

theorem Keeps.within_le (k : u.Keeps r) : k.within ≤ u :=
  weaker.mpr fun _ h => k.within_keeps.mpr (h.meet k)

theorem Keeps.outside (k : u.Keeps r) : k.within.ExactOn rᶜ := by
  intro x h
  apply k.within_keeps.mpr
  rw [(le_compl_iff_disjoint_right.mp h).eq_bot]
  exact u.keeps_bot

theorem Keeps.within_exact (k : u.Keeps r) : k.within = ⊥ ↔ u.ExactOn r := by
  rw [exact_iff]
  refine ⟨fun h x l => ?_,fun t x => k.within_keeps.mpr (t _ inf_le_right)⟩
  simpa only [inf_eq_left.mpr l] using k.within_keeps.mp (h x)

theorem one_side (h : IsAtom u) (k : u.Keeps r) : u.ExactOn r ∨ u.ExactOn rᶜ := by
  rcases h.le_iff.mp k.within_le with t|t
  · exact .inl (k.within_exact.mp t)
  exact .inr (t ▸ k.outside)

theorem local_dichotomy (h : IsAtom u) (k : u.Keeps r) (x : B) :
    u.doubt x ≤ r ∨ u.doubt x ≤ rᶜ := by
  rcases one_side h k with a|a
  · exact .inr (a.disjoint x).le_compl_left
  exact .inl ((a.disjoint x).le_compl_left.trans (compl_compl _).le)

theorem indivisible (h : IsAtom u) (x : B) : forget (u.doubt x) ≤ u :=
  weaker.mpr fun _ t => forget_keeps.mpr (local_dichotomy h t x)

end Loss

#print axioms Loss.local_fix
#print axioms Loss.local_law
#print axioms Loss.Keeps.within_keeps
#print axioms Loss.Keeps.within_le
#print axioms Loss.Keeps.outside
#print axioms Loss.Keeps.within_exact
#print axioms Loss.one_side
#print axioms Loss.local_dichotomy
#print axioms Loss.indivisible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
