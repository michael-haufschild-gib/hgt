import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringByQuestions

/-!
# The least set of questions in an atomic logic

When two different atoms exist, every sufficient collection
must contain the membership question for each atom. These
questions suffice together exactly in the atomic case.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Bases

theorem singles_iff (g : Ample B) : Faithful (singles B) ↔ IsAtomic B := by
  refine ⟨fun k => (isAtomic_iff B).mpr fun x => ?_,fun _ => atomic_separation⟩
  by_cases n : x = ⊥
  · exact .inl n
  obtain ⟨i,r,h,t,l⟩ := meets_item g n
  obtain ⟨u,⟨a,p,rfl⟩,_,b⟩ := sufficient.mp k i _ h l
  let j : Item B := ⟨rᶜ,outside l,mt compl_eq_top.mp h⟩
  have s : ¬ a ≤ rᶜ := fun v => misses.mp b (yes_iff.mp ((test_of_atom p (i := j)).mpr v))
  exact .inr ⟨_,p,((atom_test p r).resolve_right s).trans t⟩

theorem two_force (g : Ample B) (h : Faithful S) (p : IsAtom a)
    (q : IsAtom b) (e : a ≠ b) : forget aᶜ ∈ S := by
  have w := wide.mp (two_small p q e).1
  have m : a ⊔ b ≠ ⊤ := by
    intro n
    have l : aᶜ ≤ a ⊔ b := le_top.trans n.ge
    exact (g.other p).not_below q ((inf_idem _).ge.trans (with_alternative.mp l))
  let i : Item B := ⟨_,w,m⟩
  have s : a < i.val := lt_of_le_of_ne le_sup_left (fun r => i.property.1.2 (r ▸ p))
  obtain ⟨u,t,k,d⟩ := sufficient.mp h i _ p.1 s
  have eq : u = forget aᶜ := by
    apply only_cut p ((marked_atom p).mp d) s
    intro y l v
    rcases parts p q (x := y) v with r|r|r|r
    · exact (p.1 (le_bot_iff.mp (l.le.trans r.le))).elim
    · exact (l.ne r.symm).elim
    · exact (e ((q.le_iff_eq p.1).mp (l.le.trans r.le))).elim
    rw [r]
    exact yes_iff.mp k
  exact eq ▸ t

theorem least [IsAtomic B] (g : Ample B) :
    Faithful S ↔ singles B ⊆ S := by
  refine ⟨fun h => ?_,more atomic_separation⟩
  rintro _ ⟨a,p,rfl⟩
  obtain ⟨b,q,t⟩ := find_atom (g.other p).1
  exact two_force g h p q (fun e =>
    q.1 (le_bot_iff.mp ((le_inf e.ge t).trans inf_compl_eq_bot.le)))

theorem minimal (g : Ample B) :
    Minimal Faithful S ↔ IsAtomic B ∧ S = singles B := by
  constructor
  · intro h
    have t : S ⊆ singles B := fun u m => forced_form h.1 fun k =>
      (h.2 k (fun _ d => d.1) m).2 rfl
    have a := (singles_iff g).mp (more h.1 t)
    exact ⟨a,Set.Subset.antisymm t ((least g).mp h.1)⟩
  rintro ⟨a,rfl⟩
  exact ⟨atomic_separation,fun _ k _ => (least g).mp k⟩

theorem existence (g : Ample B) : (∃ S : Set (Loss B), Minimal Faithful S) ↔ IsAtomic B :=
  ⟨fun ⟨_,h⟩ => ((minimal g).mp h).1,fun h => ⟨_,(minimal g).mpr ⟨h,rfl⟩⟩⟩

#print axioms singles_iff
#print axioms two_force
#print axioms least
#print axioms minimal
#print axioms existence

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
