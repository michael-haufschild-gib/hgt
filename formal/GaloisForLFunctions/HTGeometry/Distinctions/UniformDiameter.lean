import GaloisForLFunctions.HTGeometry.Distinctions.ForcingTwoAnswers
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteHausdorffDistance

/-!
# Why the diameter has to be bounded uniformly

A reading changing even one answer distinguishes the
singleton containing that answer from the entire scale
if the latter lies beyond every finite neighbourhood.
Such a change gives a response that drops the singleton
answer after adding reference values.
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

theorem ball_reverse (t : b ∈ ball f g n {a}) : a ∈ ball f g n {b} := by
  induction n generalizing a b with
  | zero => exact (show b = a from t).symm
  | succ n ih =>
    obtain ⟨c,k,q⟩ := t
    have l : ({c} : Set Z) ⊆ ball f g 1 {b} :=
      Set.singleton_subset_iff.mpr ⟨b,rfl,q.symm⟩
    have r := ball_mono f g n l (ih k)
    rw [← ball_add,show 1+n = n+1 by omega] at r
    exact r

theorem Bounded.from_one (t : Reach f g {a} Set.univ) : Bounded f g := by
  obtain ⟨n,q⟩ := t
  refine ⟨n+n,fun u v => ?_⟩
  have l : ({a} : Set Z) ⊆ ball f g n {u} :=
    Set.singleton_subset_iff.mpr (ball_reverse (q (Set.mem_univ u)))
  rw [ball_add]
  exact ball_mono f g n l (q (Set.mem_univ v))

theorem Bounded.all (t : Bounded f g) (h : U.Nonempty) : Close f g U Set.univ := by
  obtain ⟨n,k⟩ := t
  obtain ⟨a,p⟩ := h
  exact ⟨⟨n,fun b _ => ball_mono f g n (Set.singleton_subset_iff.mpr p) (k a b)⟩,
    ⟨0,Set.subset_univ _⟩⟩

theorem uniform_from (a : Z) : Bounded f g ↔ Close f g {a} Set.univ :=
  ⟨fun t => t.all (Set.singleton_nonempty _),fun t => Bounded.from_one t.1⟩

theorem forces_bound (n : f x ≠ g x)
    (r : Retains (select f g (Close f g {f x}))) : Bounded f g := by
  apply (uniform_from (f x)).mpr
  by_contra t
  let V : Set Z := Set.univ \ {f x}
  have l : report f (testAt x V) = Set.univ := by
    unfold V
    rw [at_item,Set.insert_sdiff_singleton,Set.insert_eq_of_mem (Set.mem_univ _)]
  have k : report g (testAt x V) = V := by
    rw [at_item,Set.insert_eq_of_mem (show g x ∈ V from ⟨Set.mem_univ _,n.symm⟩)]
  have m : report f (testAt x ∅) = {f x} :=
    (at_item _ _ _).trans (Set.singleton_union.symm.trans (Set.union_empty _))
  have h := r x V
  have p : Close f g {f x} {f x} := ⟨Reach.refl _ _ _,Reach.refl _ _ _⟩
  simp only [traceAt,select,l,k,m,if_neg t,if_pos p] at h
  exact (h (Set.mem_singleton _)).2 rfl

theorem Rigid.diameters (h : Rigid F) (i j : I) : F i = F j ∨ Bounded (F i) (F j) := by
  by_cases t : ∀ x, F i x = F j x
  · exact .inl (funext t)
  obtain ⟨x,p⟩ := not_forall.mp t
  exact .inr (forces_bound p (h.keeps (Common.selectable (common_close _ _ _))))

#print axioms ball_reverse
#print axioms Bounded.from_one
#print axioms Bounded.all
#print axioms uniform_from
#print axioms forces_bound
#print axioms Rigid.diameters

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
