import GaloisForLFunctions.HTGeometry.Distinctions.AlternatingErasures

/-!
# Every coherent system has independent coordinates

The alternating differences detect precisely the original
agreements. A minimal differing region rules out collisions.
Correct coordinates in order of inclusion to prescribe arbitrary
values without altering earlier choices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

theorem Stable.test (h : Stable C F) (s : Supported C w) (t : Supported C v) :
    Agree w v A ↔ ∀ D ∈ shattered C, D ⊆ A → mode F w D = mode F v D := by
  refine ⟨fun k _ _ => h.on_region s t k,fun r => agree_iff.mpr fun a => ?_⟩
  obtain ⟨D,l,_,p⟩ := a.reduce
  have u : ∀ E ⊂ D, Agree w v E :=
    fun _ m => agree_iff.mpr (fun k => m.2 (p.2 _ m.1 k))
  apply essential_moment p
  rw [moment_sub,← h.triangular s t u,r _ (supported_shatters (s.sub t) p) l,sub_self]

theorem Stable.ext (h : Stable C F) (s : Supported C w) (t : Supported C v)
    (k : ∀ D ∈ shattered C, mode F w D = mode F v D) : w = v :=
  agree_all.mp ((h.test s t).mpr fun _ d _ => k _ d)

theorem Stable.adjust [Nontrivial R] (h : Stable C F) (s : Supported C w)
    (d : D ∈ shattered C) (r : R) :
    ∃ v, Supported C v ∧ mode F v D = r ∧ ∀ E, ¬D ⊆ E → mode F v E = mode F w E := by
  obtain ⟨v,t,e,k⟩ := correct s ((h.1 D).forces d) (r - mode F w D + moment w D)
  have g (E : Set I) (n : ¬D ⊆ E) : Agree v w E :=
    agree_complete.mpr fun _ l => k _ fun m => n (m.trans l)
  refine ⟨v,t,?_,fun E n => h.on_region t s (g E n) Set.Subset.rfl⟩
  have a := h.triangular t s (D := D) fun _ l => g _ l.2
  rw [e,add_sub_cancel_right] at a
  exact ((sub_add_cancel _ (mode F w D)).symm.trans
    ((congrArg (fun r => r + mode F w D) a).trans (sub_add_cancel _ _)))

theorem Stable.prescribe [Nontrivial R] (h : Stable C F) (g : Set I → R) :
    ∃! w, Supported C w ∧ ∀ D ∈ shattered C, mode F w D = g D := by
  let M := {U : Set (Set I) | U ⊆ shattered C ∧ LowerWithin U (shattered C) ∧
    ∃ w, Supported C w ∧ ∀ A ∈ U, mode F w A = g A}
  have z : ∅ ∈ M := ⟨Set.empty_subset _,fun _ a => a.elim,0,fun _ _ => rfl,fun _ a => a.elim⟩
  obtain ⟨U,⟨u,l,w,s,t⟩,a⟩ := (Set.toFinite M).exists_maximal ⟨_,z⟩
  by_cases k : shattered C ⊆ U
  · exact ⟨w,⟨s,fun D d => t D (k d)⟩,fun v p => h.ext p.1 s fun D d =>
      (p.2 D d).trans (t D (k d)).symm⟩
  obtain ⟨D,⟨d,n⟩,b⟩ := (Set.toFinite (shattered C \ U)).exists_minimal (Set.not_subset.mp k)
  obtain ⟨v,r,e,j⟩ := h.adjust s d (g D)
  have i : insert D U ∈ M := by
    refine ⟨Set.insert_subset d u,?_,v,r,?_⟩
    · rintro T (f|m) B y q
      · subst T
        by_cases o : B ∈ U
        · exact .inr o
        exact .inl (Set.Subset.antisymm q (b ⟨y,o⟩ q))
      exact .inr (l T m B y q)
    rintro E (f|m)
    · subst E; exact e
    exact (j E (fun y => n (l E m D d y))).trans (t E m)
  exact (n (a i (Set.subset_insert _ _) (.inl rfl))).elim

abbrev Population (C : Set (Set I)) (R : Type*) [Zero R] := {w : Set I → R // Supported C w}

def chart [Nontrivial R] (h : Stable C F) : Population C R ≃ (shattered C → R) :=
  Equiv.ofBijective (fun w D => mode F w.val D.val) ⟨fun x y e =>
    Subtype.ext (h.ext x.property y.property fun _ d => congrFun e ⟨_,d⟩),by
      intro g
      obtain ⟨w,⟨s,t⟩,_⟩ := h.prescribe (expand g)
      exact ⟨⟨_,s⟩,funext fun D => (t D.val D.property).trans (expand_apply _ D)⟩⟩

#print axioms Stable.test
#print axioms Stable.ext
#print axioms Stable.adjust
#print axioms Stable.prescribe
#print axioms chart

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
