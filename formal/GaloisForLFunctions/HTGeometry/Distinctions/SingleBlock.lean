import GaloisForLFunctions.HTGeometry.Distinctions.TruthClasses

/-!
# Which part of a loss is determined by a single block?

The greatest label of a nonempty class is its upper answer.
Pasting inside that class detects exactly the language on this
region. Everything outside remains available for a free choice
of a further loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

def fiber (u : Loss B) (m : B) : Set B := {x | u.may x = m}

theorem mem : x ∈ fiber u m ↔ u.may x = m := Iff.rfl

theorem below (k : x ∈ fiber u m) : x ≤ m := (u.above _).trans (mem.mp k).le

theorem maximum (k : u.Keeps m) : IsGreatest (fiber u m) m :=
  ⟨k,fun _ l => below l⟩

theorem fiber_splice (k : u.Keeps m) (t : a ∈ full u) : a ⊓ m ∈ fiber u m := by
  rw [mem,k.restrict,full_iff.mp t,top_inf_eq]

theorem patch_restrict (r a b m : B) :
    patch r (a ⊓ m) (b ⊓ m) = patch r a b ⊓ m := by
  rw [patch,patch,inf_sup_right,inf_right_comm a,inf_right_comm b]

theorem freedom (k : u.Keeps m) : Free (fiber u m) r ↔ u.Keeps (r ⊓ m) := by
  constructor
  · intro e
    have h := hit u rᶜ
    rw [doubt_neg] at h
    have l := e _ (fiber_splice k h) _ (fiber_splice k (hit u r))
    rw [patch_restrict,patch_mem,mem,k.restrict,(u.keeps_doubt r).neg.eq] at l
    rw [← zero,k.doubt_cut]
    exact (le_compl_iff_disjoint_left.mp (l.ge.trans inf_le_left)).eq_bot
  intro i a l b j
  have g : u.Keeps (rᶜ ⊓ m) := by
    simpa only [compl_inf,inf_sup_right,compl_inf_eq_bot,sup_bot_eq] using i.neg.meet k
  have f (s x : B) (p : u.Keeps (s ⊓ m)) (h : x ∈ fiber u m) :
      u.may (x ⊓ s) = m ⊓ s := by
    have e : x ⊓ (s ⊓ m) = x ⊓ s := by
      rw [← inf_assoc,inf_right_comm,inf_eq_left.mpr (below h)]
    rw [← e,p.restrict,mem.mp h,← inf_assoc,inf_right_comm,inf_idem]
  rw [mem,patch,alternative,f r a i l,f rᶜ b g j,split_at]

theorem restrict_keeps (k : u.Keeps m) :
    (u.restrict m).Keeps r ↔ u.Keeps (r ⊓ m) := by
  change cut u m r = r ↔ _
  rw [cut_kept,inf_eq_left.mpr (k.le.mpr (show r ⊓ m ≤ m from inf_le_right)),fixed (u := u)]
  exact ⟨fun t => le_inf t (k.le.mpr inf_le_right),fun t => t.trans inf_le_left⟩

theorem local_free (k : u.Keeps m) : Free (fiber u m) r ↔ (u.restrict m).Keeps r :=
  (freedom k).trans (restrict_keeps k).symm

theorem local_fiber (k : u.Keeps m) : fiber (u.restrict m) m = fiber u m := by
  ext x
  constructor
  · intro l
    have e := mem.mp l
    rw [restrict_on (below l),inf_eq_left.mpr (k.le.mpr (below l))] at e
    exact e
  intro l
  rw [mem,restrict_on (below l),mem.mp l,inf_idem]

theorem same_fiber (h : u.Keeps m) (k : v.Keeps m) :
    fiber u m = fiber v m ↔ u.restrict m = v.restrict m := by
  constructor
  · intro e
    have a (r) : (u.restrict m).Keeps r ↔ (v.restrict m).Keeps r := by
      rw [← local_free h,e,local_free k]
    exact le_antisymm (weaker.mpr fun _ => (a _).mpr) (weaker.mpr fun _ => (a _).mp)
  intro e
  rw [← local_fiber h,e,local_fiber k]

#print axioms maximum
#print axioms freedom
#print axioms restrict_keeps
#print axioms local_free
#print axioms local_fiber
#print axioms same_fiber

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
