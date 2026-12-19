import GaloisForLFunctions.HTGeometry.Distinctions.FiniteNets

/-!
# Which finite experiments distinguish whole responses?

Replace a disagreement by one differing item and
finitely many reference answers. This is possible at
every disagreement exactly when finitely many balls
of finite radius cover the scale.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


variable {P : Set Z → Prop}
variable {n m : ℕ} {D E : Set Z}

variable {R : Sample X Z → Set Z} {Q : Set Z → Prop}

theorem item_difference (k : report f A ≠ report g A) :
    ∃ x, f x ∈ report f A ∧ f x ≠ g x := by
  by_contra n
  have e {p} (m : p ∈ A) : label f p = label g p := by
    cases p with
    | inl x => exact by_contra fun t => n ⟨x,⟨_,m,rfl⟩,t⟩
    | inr => rfl
  apply k
  apply Set.Subset.antisymm
  · rintro _ ⟨_,l,rfl⟩
    exact ⟨_,l,(e l).symm⟩
  rintro _ ⟨_,l,rfl⟩
  exact ⟨_,l,e l⟩

theorem one_finite_test (k : report f A ≠ report g A)
    (t : FiniteNet f g (report f A)) :
    ∃ x, ∃ U : Set Z, U.Finite ∧ report f (testAt x U) ≠ report g (testAt x U) ∧
      Close f g (report f (testAt x U)) (report f A) := by
  obtain ⟨x,l,r⟩ := item_difference k
  obtain ⟨W,p,s,n,v⟩ := t.within
  refine ⟨x,W \ {f x},p.sdiff,?_,?_⟩
  · rw [at_item,at_item]
    intro e
    have m : f x ∈ insert (g x) (W \ {f x}) := e ▸ Set.mem_insert _ _
    exact m.elim r fun d => d.2 rfl
  rw [at_item,Set.insert_sdiff_singleton]
  exact ⟨⟨n,v.trans (ball_mono f g n (Set.subset_insert _ _))⟩,
    Reach.of_subset _ _ (Set.insert_subset l s)⟩

theorem agree_at (s : select f g P A = select f g Q A)
    (k : report f A ≠ report g A) :
    P (report f A) ↔ Q (report f A) := by
  refine ⟨fun t => by_contra fun d => k ?_,fun d => by_contra fun t => k ?_⟩
  · rwa [select,select,if_pos t,if_neg d] at s
  rw [select,select,if_pos d,if_neg t] at s
  exact s.symm

theorem probes_determine (t : FiniteNet f g Set.univ)
    (h : Available (duo f g) T) (k : Available (duo f g) R)
    (e : ∀ x (U : Set Z), U.Finite → T (testAt x U) = R (testAt x U)) : T = R := by
  obtain ⟨P,p,rfl⟩ := selection.mp h
  obtain ⟨Q,q,rfl⟩ := selection.mp k
  apply (select_unique p q).mpr
  intro A a
  obtain ⟨x,U,l,d,r⟩ := one_finite_test a (t.top _)
  have s := ((common_iff.mp p _ _ r).symm.trans (agree_at (e x U l) d)).trans
    (common_iff.mp q _ _ r)
  exact ⟨s,(p A).symm.trans (s.trans (q A))⟩

theorem determined : Determined f g ↔ f = g ∨ FiniteNet f g Set.univ := by
  constructor
  · intro d
    by_cases e : ∀ x, f x = g x
    · exact .inl (funext e)
    obtain ⟨_,n⟩ := not_forall.mp e
    exact .inr (d.requires n)
  rintro (rfl|n) T R h k e
  · funext A
    exact ((duo_iff.mp h A).elim (fun p => p A rfl) (fun p => p A rfl)).trans
      ((duo_iff.mp k A).elim (fun p => p A rfl) (fun p => p A rfl)).symm
  exact probes_determine n h k fun x _ m => e _ (finite_test x m)

theorem two_tests :
    Rigid (duo f g) ↔ FiniteRigid f g ∧ Determined f g := by
  constructor
  · intro h
    obtain l|l := two_rigid.mp h
    · exact ⟨finite_rigid.mpr (.inl l),determined.mpr (.inl l)⟩
    refine ⟨finite_rigid.mpr (.inr ?_),?_⟩
    · obtain ⟨n,p⟩ := l
      exact fun a b => ⟨n,p a b⟩
    rcases isEmpty_or_nonempty Z with z|z
    · exact determined.mpr (.inl (funext fun x => z.elim (f x)))
    obtain ⟨a⟩ := z
    exact determined.mpr (.inr ⟨{a},Set.finite_singleton _,((uniform_from _).mp l).1⟩)
  rintro ⟨t,d⟩ T h
  rcases t _ h with l|l
  · exact ⟨false,d _ _ h (available (duo f g) false) l⟩
  exact ⟨true,d _ _ h (available (duo f g) true) l⟩

#print axioms item_difference
#print axioms one_finite_test
#print axioms agree_at
#print axioms probes_determine
#print axioms determined
#print axioms two_tests

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
