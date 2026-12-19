import GaloisForLFunctions.HTGeometry.Distinctions.InteractionExamples

/-!
# A prime natural law at every finite arity

Use an edge exactly between neighbors in the priority list.
Every nonempty proper group has a boundary edge. Its endpoint
inside the group is distinguished by the endpoint outside.
No nonsingleton proper group can be factored off.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

namespace BinaryFactors

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}
variable {e r : Prop} {a b c d : I}

def Next (T : Good I) (a b : I) :=
  precedes T a b ∧ ∀ x, precedes T a x → ¬ precedes T x b

def Near (T : Good I) (a b : I) := Next T a b ∨ Next T b a

theorem Next.unique_after (p : Next T a b) (q : Next T a c) : b = c := by
  by_contra n
  exact (precedes_total ((all_inputs T).2 b) n).elim (q.2 b p.1) (p.2 c q.1)

theorem Next.unique_before (p : Next T b a) (q : Next T c a) : b = c := by
  by_contra n
  exact (precedes_total ((all_inputs T).2 b) n).elim (fun h => p.2 c h q.1)
    (fun h => q.2 b h p.1)

theorem previous (k : precedes T i j) : ∃ x, Next T x j := by
  obtain ⟨x,p,s⟩ := last T (A := {x | precedes T x j}) ⟨_,k⟩
  exact ⟨x,p,fun y u v => precedes_asymm u (s _ v (precedes_ne u).symm)⟩

theorem boundary (T : Good I) (l : A.Nonempty) (s : A ⊂ Set.univ) :
    ∃ a ∈ A, ∃ b ∉ A, Near T a b := by
  obtain ⟨i,p,h⟩ := first T l
  obtain ⟨j,⟨_,q⟩,k⟩ := first T (Set.sdiff_nonempty.mpr s.2)
  have n : i ≠ j := fun e => q (e ▸ p)
  rcases precedes_total ((all_inputs T).2 i) n with r|r
  · obtain ⟨x,u⟩ := previous r
    have w : x ∈ A := by_contra fun v =>
      precedes_asymm u.1 (k _ ⟨trivial,v⟩ (precedes_ne u.1))
    exact ⟨x,w,j,q,Or.inl u⟩
  obtain ⟨x,u⟩ := previous r
  have w : x ∉ A := fun v => precedes_asymm u.1 (h _ v (precedes_ne u.1))
  exact ⟨i,p,x,w,Or.inr u⟩

theorem boundary_unique (p : ∀ i j, Edge T i j ↔ Near T i j)
    (v : view T a b = view T i b) (t : Near T a b) : a = i := by
  obtain ⟨r,u⟩ := (view_iff _ _ _ _ _ _).mp v
  have m := (p i b).mp (u.mp ((p a b).mpr t))
  rcases t with t|t
  · exact t.unique_before (m.resolve_right (fun l => precedes_asymm (r.mp t.1) l.1))
  exact t.unique_after (m.resolve_left (fun l => precedes_asymm t.1 (r.mpr l.1)))

theorem path_prime (p : ∀ i j, Edge T i j ↔ Near T i j) : Prime T := by
  intro A w k i u j v
  obtain ⟨a,l,b,r,t⟩ := boundary T ⟨_,u⟩ k
  exact (boundary_unique p (w _ l _ u _ r) t).symm.trans (boundary_unique p (w _ l _ v _ r) t)

theorem prime_at_every_arity (I : Type u) : (∃ T : Good I, Prime T) ↔ Finite I := by
  refine ⟨fun ⟨T,_⟩ => finite_inputs T,fun h => ?_⟩
  obtain ⟨T⟩ := (finite_arity I).mpr h
  obtain ⟨U,t,k⟩ := realize (priority T) (Near T) (fun _ _ e => Or.symm e)
    (fun _ e => e.elim (fun h => precedes_ne h.1 rfl) (fun h => precedes_ne h.1 rfl))
  refine ⟨U,path_prime fun i j => (k i j).trans ?_⟩
  simp only [Near,Next,precedes,t,priority]

#print axioms Next.unique_after
#print axioms Next.unique_before
#print axioms previous
#print axioms boundary
#print axioms boundary_unique
#print axioms path_prime
#print axioms prime_at_every_arity

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
