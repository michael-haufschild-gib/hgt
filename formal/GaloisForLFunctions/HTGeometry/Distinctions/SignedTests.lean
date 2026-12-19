import GaloisForLFunctions.HTGeometry.Distinctions.Recombination

/-!
# Signed tests for the existence of a nonnegative completion

Universal signed gluing turns a family of consistent reports into
one signed population. Existence of positive completions amounts to
eliminating its negative entries without changing the reports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def LocallyPositive (H : Set (Set I)) (w : Set I → R) :=
  ∀ A ∈ H, ∃ v, Positive v ∧ Agree v w A

def Repairable (H : Set (Set I)) (R : Type*) [AddCommGroup R] [LinearOrder R] :=
  ∀ w : Set I → R, LocallyPositive H w → ∃ u, Positive u ∧ ∀ A ∈ H, Agree u w A

omit [IsOrderedAddMonoid R] in
theorem repair_iff : PositiveGlue Set.univ H R ↔ Repairable H R := by
  constructor
  · intro g x k
    have q (A : Set I) : ∃ v, A ∈ H → Positive v ∧ Agree v x A := by
      by_cases a : A ∈ H
      · obtain ⟨v,t⟩ := k _ a
        exact ⟨v,fun _ => t⟩
      exact ⟨0,fun n => (a n).elim⟩
    choose z p using q
    have j : Joint Set.univ H z x := ⟨all_supported _,fun _ a => (p _ a).2.symm⟩
    obtain ⟨u,h,t⟩ := g z (j.consistency (fun _ _ => all_supported _)) (fun _ a => (p _ a).1)
    exact ⟨u,t,fun _ a => (h.2 _ a).trans (p _ a).2⟩
  intro g z t p
  obtain ⟨w,j⟩ := all_independent.glues H z t
  obtain ⟨u,h,k⟩ := g w fun _ a => ⟨_,p _ a,(j.2 _ a).symm⟩
  exact ⟨u,⟨all_supported _,fun _ a => (k _ a).trans (j.2 _ a)⟩,h⟩

omit [Fintype I] in
theorem within (h : H.Nonempty) : (∅ : Set I) ∈ observed H :=
  ⟨_,h.choose_spec,Set.empty_subset _⟩

omit [Fintype I] in
theorem sub_observed (d : D ∈ observed H) (l : A ⊆ D) : A ∈ observed H := by
  obtain ⟨B,b,k⟩ := d
  exact ⟨B,b,l.trans k⟩

omit [Fintype I] in
theorem single_observed (a : i ∈ ⋃₀ H) : ({i} : Set I) ∈ observed H := by
  obtain ⟨B,b,k⟩ := a
  exact ⟨B,b,Set.singleton_subset_iff.mpr k⟩

def together (H : Set (Set I)) (i j : I) := ∃ A ∈ H, i ∈ A ∧ j ∈ A

def CompleteIn (H : Set (Set I)) (S : Set I) := ∀ i ∈ S, ∀ j ∈ S, together H i j

def Conformal (H : Set (Set I)) := ∀ S, CompleteIn H S → S ∈ observed H

def sparseOn (S : Set I) := {T | (S ∩ T).Subsingleton}

omit [Fintype I] in
theorem sparse_small (d : D ∈ shattered (sparseOn S)) (l : D ⊆ S) : D.Subsingleton := by
  obtain ⟨T,t,k⟩ := d D
  exact fun i a j b => t (show i ∈ S ∩ T from ⟨l a,(match_iff.mp k _ a).mpr a⟩)
    (show j ∈ S ∩ T from ⟨l b,(match_iff.mp k _ b).mpr b⟩)

omit [Fintype I] in
theorem CompleteIn.small (k : CompleteIn H S) (h : H.Nonempty)
    (d : D.Subsingleton) (l : D ⊆ S) : D ∈ observed H := by
  by_cases e : D = ∅
  · rw [e]; exact within h
  obtain ⟨i,t⟩ := Set.nonempty_iff_ne_empty.mpr e
  obtain ⟨A,a,u,_⟩ := k _ (l t) _ (l t)
  exact ⟨A,a,fun j b => (d t b) ▸ u⟩

theorem sparse_forced (p : Positive w) (s : Supported (sparseOn S) v)
    (k : CompleteIn H S) (g : ∀ A ∈ H, Agree w v A) : Supported (sparseOn S) w := by
  intro T n
  by_contra d
  apply n
  intro i a j b
  obtain ⟨A,h,f,l⟩ := k _ a.1 _ b.1
  obtain ⟨U,t,q⟩ := p.local_record s (g _ h) d
  exact t (show i ∈ S ∩ U from ⟨a.1,(match_iff.mp q _ f).mpr a.2⟩)
    (show j ∈ S ∩ U from ⟨b.1,(match_iff.mp q _ l).mpr b.2⟩)

theorem sparse_agreement (p : Positive w) (s : Supported (sparseOn S) v)
    (h : H.Nonempty) (k : CompleteIn H S) (g : ∀ A ∈ H, Agree w v A) : Agree w v S := by
  apply (agree_test (sparse_forced p s k g) s).mpr
  intro D d l
  obtain ⟨A,a,t⟩ := k.small h (sparse_small d l) l
  exact (g _ a).sample t

#print axioms repair_iff
#print axioms sparse_small
#print axioms sparse_forced
#print axioms sparse_agreement

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
