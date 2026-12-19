import GaloisForLFunctions.HTGeometry.Distinctions.FixedExterior

/-!
# When every discrepancy must have another explanation

The gap between local and joint detection is exact. A minimal
detector that cannot be isolated always has an incomparable
companion. One-erasure families make this gap as large as possible
among nonempty proper families of records.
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

def Isolated (w : Set I → R) (A : Set I) :=
  Essential entry w A ∧ ∀ B, Essential entry w B → B = A

theorem isolated_iff :
    Isolated w A ↔ ∀ B, Detects entry w B ↔ A ⊆ B := by
  constructor
  · rintro ⟨e,t⟩
    refine principal.mp ⟨fun B d => ?_,e.1⟩
    obtain ⟨V,u,_,v⟩ := d.reduce
    exact t V v ▸ u
  intro h
  have d := (h _).mpr Set.Subset.rfl
  refine ⟨⟨d,fun _ _ t => (h _).mp t⟩,fun B k => ?_⟩
  have l := (h _).mp k.1
  exact Set.Subset.antisymm (k.2 _ l d) l

theorem companion (u : Supported C w) (d : Essential entry w A)
    (n : A ∉ fixedOutside C) :
    ∃ B, Essential entry w B ∧ ¬A ⊆ B ∧ ¬B ⊆ A := by
  by_contra g
  have t : Isolated w A := by
    refine ⟨d,fun B e => ?_⟩
    by_contra m
    exact g ⟨B,e,fun p => m (Set.Subset.antisymm (e.2 _ p d.1) p),
      fun p => m (Set.Subset.antisymm p (d.2 _ p e.1))⟩
  obtain ⟨r,S,k⟩ := principal.mpr (isolated_iff.mp t)
  exact n (necessity u r (fun e => k (by rw [e]; simp [total])))

omit [Fintype I] in
theorem proper_all (h : Completes C) (n : A ≠ Set.univ) : A ∈ shattered C := by
  obtain ⟨i,m⟩ := Set.nonempty_compl.mpr n
  intro S
  obtain ⟨T,⟨q,t⟩,_⟩ := h i S
  exact ⟨T,q,match_iff.mpr fun j k => t j (fun e => m (e ▸ k))⟩

omit [Fintype I] in
theorem proper_only [Nonempty I] (h : Completes C) :
    A ∈ shattered C ↔ A ≠ Set.univ := by
  refine ⟨fun g e => ?_,proper_all h⟩
  subst A
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨S,s⟩ := h.nonempty
  obtain ⟨T,t,w⟩ := g (toggle {i} S)
  have r := Set.ext fun j => match_iff.mp w j (Set.mem_univ _)
  exact (completion_iff.mp h _ _).mp (r ▸ t) s

omit [Fintype I] in
theorem isolated_only (h : Completes C) (a : C.Nonempty) :
    A ∈ fixedOutside C ↔ A = ∅ := by
  constructor
  · rintro ⟨S,w⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i k
    have t := w (show S ∈ block entry Aᶜ S from fun _ _ => (entry _).refl _)
    have q : toggle {i} S ∈ C := w
      (exterior.mpr (change_exterior (Set.singleton_subset_iff.mpr k) S))
    exact (completion_iff.mp h i S).mp q t
  rintro rfl
  obtain ⟨S,w⟩ := a
  refine ⟨S,fun T t => ?_⟩
  have p := exterior.mp t
  rw [Set.sdiff_empty,Set.sdiff_empty] at p
  exact p.symm ▸ w

theorem coupled (h : Completes C) (u : Supported C w) (d : Essential entry w A)
    (n : A.Nonempty) : ∃ B, Essential entry w B ∧ ¬A ⊆ B ∧ ¬B ⊆ A := by
  haveI : Nonempty I := ⟨n.choose⟩
  exact companion u d (mt (isolated_only h h.nonempty).mp n.ne_empty)

#print axioms isolated_iff
#print axioms companion
#print axioms proper_all
#print axioms proper_only
#print axioms isolated_only
#print axioms coupled

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
