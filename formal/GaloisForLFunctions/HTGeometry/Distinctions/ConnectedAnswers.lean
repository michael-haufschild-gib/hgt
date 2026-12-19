import GaloisForLFunctions.HTGeometry.Distinctions.FiniteExperiments

/-!
# Finite rigid behaviour is exactly connectedness

At a site of disagreement compare its singleton to
that singleton with one arbitrary reference. Agreement
with one reading on these probes alone forces every
answer into the same component.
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

theorem FiniteRigid.connects (h : FiniteRigid f g) (m : f x ≠ g x) (b : Z) :
    ∃ n, b ∈ ball f g n {f x} := by
  by_cases d : b = f x
  · exact ⟨0,d⟩
  let P := Close f g {f x}
  have k := h _ (common_close f g {f x}).dual
  have l : report f (testAt x ∅) = {f x} :=
    (at_item _ _ _).trans (Set.singleton_union.symm.trans (Set.union_empty _))
  have r : report g (testAt x ∅) = {g x} :=
    (at_item _ _ _).trans (Set.singleton_union.symm.trans (Set.union_empty _))
  have t : P (report f (testAt x ∅)) := by
    rw [l]
    exact ⟨Reach.refl _ _ _,Reach.refl _ _ _⟩
  have a := k.resolve_right fun z =>
    m (Set.singleton_eq_singleton_iff.mp
      (l.symm.trans (((show select f g P (testAt x ∅) = report f (testAt x ∅)
        from if_pos t).symm.trans (z _ (finite_test x Set.finite_empty))).trans r)))
  have p : P (report f (testAt x {b})) := by
    by_contra n
    have e := a _ (finite_test x (Set.finite_singleton b))
    change select f g P (testAt x {b}) = report f (testAt x {b}) at e
    rw [select,if_neg n,at_item,at_item] at e
    exact (show f x ∈ ({g x,b} : Set Z) by rw [e]; exact .inl rfl).elim m (Ne.symm d)
  obtain ⟨n,q⟩ := p.1
  exact ⟨n,q (by rw [at_item]; exact .inr rfl)⟩

theorem finite_rigid :
    FiniteRigid f g ↔ f = g ∨ Connected f g := by
  constructor
  · intro h
    by_cases l : ∀ x, f x = g x
    · exact .inl (funext l)
    obtain ⟨x,p⟩ := not_forall.mp l
    refine .inr fun a b => ?_
    obtain ⟨m,u⟩ := h.connects p a
    obtain ⟨n,v⟩ := h.connects p b
    refine ⟨m+n,?_⟩
    rw [ball_add]
    exact ball_mono f g n (Set.singleton_subset_iff.mpr (ball_reverse u)) v
  rintro (rfl|t)
  · intro T p
    obtain ⟨i,e⟩ := ((two_rigid (f := f) (g := f)).mpr (.inl rfl)) _ p
    cases i <;> exact .inl fun A _ => congrFun e A
  exact t.one_choice

theorem number_line : FiniteRigid (id : ℕ → ℕ) Nat.succ ∧
    ¬Determined (id : ℕ → ℕ) Nat.succ := by
  refine ⟨Connected.one_choice (fun a b => ⟨_,all_connected a b⟩),fun p => ?_⟩
  exact changes_at_infinity (congrFun
    (p _ _ switching_available (available stepPair false) (fun _ => agrees_on_finite)) _)

#print axioms FiniteRigid.connects
#print axioms finite_rigid
#print axioms number_line

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
