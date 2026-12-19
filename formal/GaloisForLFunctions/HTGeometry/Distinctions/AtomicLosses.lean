import GaloisForLFunctions.HTGeometry.Distinctions.PairsFromImplication

/-!
# Recovering the order of losses from its atoms

In an atomic Boolean algebra every failed implication has
an atomic witness. Every loss of expressibility is witnessed
by a minimal loss below it, and conversely this property
of the order of losses forces the original algebra to be atomic.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

theorem pair_keeps (a : IsAtom p) (b : IsAtom q) :
    (forget (p ⊔ q)).Keeps x ↔ (p ≤ x ↔ q ≤ x) := by
  rw [forget_keeps,sup_le_iff,sup_le_iff]
  constructor
  · rintro (h|h)
    · exact iff_of_true h.1 h.2
    exact iff_of_false (fun k => a.1 (le_bot_iff.mp ((le_inf k h.1).trans inf_compl_eq_bot.le)))
      (fun k => b.1 (le_bot_iff.mp ((le_inf k h.2).trans inf_compl_eq_bot.le)))
  intro h
  by_cases r : p ≤ x
  · exact .inl ⟨r,h.mp r⟩
  exact .inr ⟨(atom_test a x).resolve_left r,(atom_test b x).resolve_left (mt h.mpr r)⟩

theorem atomic_hit (a : IsAtom p) : p ≤ x ↔ ¬Disjoint p x := by
  refine ⟨fun h t => a.1 (le_bot_iff.mp ((le_inf le_rfl h).trans t.eq_bot.le)),fun h => ?_⟩
  exact (atom_test a x).resolve_right fun l => h (le_compl_iff_disjoint_right.mp l)

theorem affected (a : IsAtom p) (b : IsAtom q) :
    p ≤ u.may q ↔ q ≤ u.may p := by
  rw [atomic_hit a,← slide,disjoint_comm,← atomic_hit b]

theorem pair_below (a : IsAtom p) (b : IsAtom q) : forget (p ⊔ q) ≤ u ↔ p ≤ u.may q := by
  constructor
  · intro h
    exact ((pair_keeps a b).mp (weaker.mp h _ (u.keeps_may q))).mpr (u.above _)
  intro h
  exact weaker.mpr fun _ k => (pair_keeps a b).mpr
    ⟨fun t => ((affected a b).mp h).trans (k.le.mpr t),fun t => h.trans (k.le.mpr t)⟩

theorem source_atomic (h : IsAtomic (Loss B)) : IsAtomic B := by
  apply (isAtomic_iff B).mpr
  intro r
  rcases eq_or_ne (forget r) ⊥ with e|e
  · rcases forget_trivial.mp e with k|k
    · exact .inl k
    exact .inr ⟨_,k,le_rfl⟩
  obtain ⟨u,x,t⟩ := ((isAtomic_iff _).mp h _).resolve_left e
  obtain ⟨p,q,a,b,n,rfl⟩ := minimal.mp x
  exact .inr ⟨p,a,le_sup_left.trans ((forget_order (two_small a b n).1).mp t)⟩

theorem find_atom [IsAtomic B] (n : x ≠ ⊥) : ∃ p, IsAtom p ∧ p ≤ x :=
  (IsAtomic.eq_bot_or_exists_atom_le x).resolve_left n

theorem atomic_witness [IsAtomic B] (a : IsAtom p) (h : p ≤ u.may x) :
    ∃ q, IsAtom q ∧ q ≤ x ∧ p ≤ u.may q := by
  have k := (atomic_hit a).mp h
  rw [← slide,disjoint_iff] at k
  obtain ⟨q,b,l⟩ := find_atom k
  exact ⟨q,b,l.trans inf_le_right,(affected a b).mpr (l.trans inf_le_left)⟩

theorem first_witness [IsAtomic B] (h : ¬u.Keeps x) :
    ∃ v ≤ u, IsAtom v ∧ ¬v.Keeps x := by
  obtain ⟨p,a,l⟩ := find_atom (mt without.mpr (mt fixed.mpr h))
  obtain ⟨q,b,t,r⟩ := atomic_witness a (l.trans inf_le_left)
  have k : ¬p ≤ x := fun e => a.1 (le_bot_iff.mp ((le_inf e
    (l.trans inf_le_right)).trans inf_compl_eq_bot.le))
  exact ⟨_,(pair_below a b).mpr r,pair_loss a b (fun e => k (e.symm ▸ t)),
    fun m => k (((pair_keeps a b).mp m).mpr t)⟩

theorem atomic_loss : IsAtomic (Loss B) ↔ IsAtomic B := by
  refine ⟨source_atomic,fun h => (isAtomic_iff _).mpr fun u => ?_⟩
  rcases eq_or_ne u ⊥ with e|e
  · exact .inl e
  obtain ⟨x,n⟩ := changes e
  obtain ⟨v,l,a,_⟩ := first_witness n
  exact .inr ⟨v,a,l⟩

theorem compare [IsAtomic B] :
    u ≤ v ↔ ∀ w, IsAtom w → w ≤ u → w ≤ v := by
  refine ⟨fun h _ _ k => k.trans h,fun h => weaker.mpr fun x t => ?_⟩
  by_contra n
  obtain ⟨w,l,a,b⟩ := first_witness n
  exact b (weaker.mp (h w a l) _ t)

end Loss

#print axioms Loss.pair_keeps
#print axioms Loss.atomic_hit
#print axioms Loss.affected
#print axioms Loss.pair_below
#print axioms Loss.source_atomic
#print axioms Loss.atomic_witness
#print axioms Loss.first_witness
#print axioms Loss.atomic_loss
#print axioms Loss.compare

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
