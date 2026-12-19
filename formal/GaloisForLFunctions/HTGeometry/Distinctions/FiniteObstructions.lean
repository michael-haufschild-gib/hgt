import GaloisForLFunctions.HTGeometry.Distinctions.LostDifferences
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Every failure of simultaneous prediction has a finite witness

There may be infinitely many states and infinitely many changes.
Questions separating two states on each finite collection yield
one separating question on all changes by taking an ultralimit.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

open Filter

def limitQuestion {J : Type*} (u : Ultrafilter J) (p : J → Set X) :=
  {x | {j | x ∈ p j} ∈ u}

theorem near {J : Type*} (u : Ultrafilter J) (p : J → Set X) (x : X) :
    ∀ᶠ j in u.toFilter, x ∈ p j ↔ x ∈ limitQuestion u p := by
  by_cases h : x ∈ limitQuestion u p
  · have t : ∀ᶠ j in u.toFilter, x ∈ p j := h
    exact t.mono fun _ a => iff_of_true a h
  have t : ∀ᶠ j in u.toFilter, x ∉ p j :=
    Ultrafilter.compl_mem_iff_notMem.mpr (show {j | x ∈ p j} ∉ u from h)
  exact t.mono fun _ a => iff_of_false a h

theorem limit_predicts {J : Type*} (u : Ultrafilter J) (p : J → Set X)
    (h : ∀ᶠ j in u.toFilter, Predicts f (p j)) : Predicts f (limitQuestion u p) := by
  apply predicts_iff.mpr
  intro x y e
  obtain ⟨j,⟨⟨⟨a,b⟩,c⟩,d⟩,t⟩ :=
    (((h.and (near u p x)).and (near u p y)).and (near u p (f x))).and (near u p (f y)) |>.exists
  exact d.symm.trans ((predicts_iff.mp a x y (b.trans (e.trans c.symm))).trans t)

theorem lost_mono (l : B ⊆ A) (u : lost F B x y) : lost F A x y :=
  same_answer.mpr fun _ p => unavoidable (F := F) (A := B) (fun _ a => p _ (l a)) u

theorem finite_loss : lost F A x y ↔ ∃ B ⊆ A, B.Finite ∧ lost F B x y := by
  refine ⟨fun t => ?_,fun ⟨_,l,_,v⟩ => lost_mono l v⟩
  by_contra n
  have sep (D : Finset I) : ∃ P ∈ questions F (A ∩ ↑D), ¬(x ∈ P ↔ y ∈ P) := by
    by_contra k
    exact n ⟨_,Set.inter_subset_left,D.finite_toSet.inter_of_right _,
      same_answer.mpr fun _ p => by_contra fun e => k ⟨_,p,e⟩⟩
  choose p s d using sep
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  have a : limitQuestion u p ∈ questions F A := by
    intro i l
    apply limit_predicts
    have v : ∀ᶠ D in u.toFilter, ({i} : Finset I) ≤ D :=
      (eventually_ge_atTop {i}).filter_mono (Ultrafilter.of_le _)
    exact v.mono fun D b => s D _ ⟨l,b (Finset.mem_singleton_self _)⟩
  obtain ⟨D,q,r⟩ := ((near u p x).and (near u p y)).exists
  exact d D (q.trans ((unavoidable a t).trans r.symm))

theorem compact : Observable F A ↔ ∀ B ⊆ A, B.Finite → Observable F B := by
  refine ⟨fun g _ l _ => g.down l,fun h x y e => ?_⟩
  obtain ⟨B,l,d,t⟩ := finite_loss.mp (show lost F A x y from e)
  exact h _ l d t

def Obstruction (F : I → X → X) (A : Set I) :=
  ¬Observable F A ∧ ∀ B ⊂ A, Observable F B

theorem obstruction_below (n : ¬Observable F A) :
    ∃ B ⊆ A, B.Finite ∧ Obstruction F B := by
  have e : ∃ D ⊆ A, D.Finite ∧ ¬Observable F D := by_contra
    fun t => n (compact.mpr fun _ l d => by_contra fun k => t ⟨_,l,d,k⟩)
  obtain ⟨D,l,d,k⟩ := e
  let M := {B | B ⊆ D ∧ ¬Observable F B}
  have f : M.Finite := d.finite_subsets.subset (fun _ p => p.1)
  obtain ⟨B,⟨q,v⟩,m⟩ := f.exists_minimal ⟨_,Set.Subset.rfl,k⟩
  exact ⟨B,q.trans l,d.subset q,v,fun _ b =>
    by_contra fun p => b.2 (m ⟨b.1.trans q,p⟩ b.1)⟩

theorem Obstruction.finite (t : Obstruction F A) : A.Finite := by
  obtain ⟨B,l,k,v⟩ := obstruction_below t.1
  have e : A ⊆ B := by_contra fun n => v.1 (t.2 B ⟨l,n⟩)
  exact k.subset e

#print axioms limit_predicts
#print axioms finite_loss
#print axioms compact
#print axioms obstruction_below
#print axioms Obstruction.finite

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
