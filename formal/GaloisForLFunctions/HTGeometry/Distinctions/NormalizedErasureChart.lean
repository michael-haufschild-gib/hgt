import GaloisForLFunctions.HTGeometry.Distinctions.AllErasureSystems

/-!
# A unique normalized chart for every system

Normalize the inverse chart by taking the alternating sum of
its restrictions to coordinate subspaces. This removes the
freedom in the coordinate description. Equality of operators
is tested only on supported populations.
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

variable {e d : Population C R ≃ (shattered C → R)}

variable {G : Set I → (Set I → R) → Set I → R}

def Same (C : Set (Set I)) (F G : Set I → (Set I → R) → Set I → R) :=
  ∀ A w, Supported C w → F A w = G A w

theorem Stable.transport (h : Stable C F) (k : Same C F G) : Stable C G := by
  constructor
  · intro A
    refine ⟨fun w s => ?_,fun w s => ?_,fun B w v s t a => ?_⟩
    · rw [← k A _ s]; exact (h.1 A).1 _ s
    · rw [← k A _ s]; exact (h.1 A).2.1 _ s
    rw [← k A _ s,← k A _ t]; exact (h.1 A).2.2 B _ _ s t a
  intro A B l w s
  rw [← k B w s,← k A _ ((h.1 B).1 _ s),h.2 A B l w s]

def Normal (e : Population C R ≃ (shattered C → R)) :=
  ∀ z (D : shattered C), (∑ E ∈ pieces D.val,
    sign E (sign D.val (moment (e.symm (mask E z)).val D.val))) = z D

theorem normalized_iff :
    Normal e ↔ ∀ (w : Population C R) (D : shattered C), mode (project e) w.val D.val = e w D := by
  constructor
  · intro h w D
    rw [← h (e w) D]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [project_at _ _ w.property]
  intro h z D
  have t := h (e.symm z) D
  rw [e.apply_symm_apply] at t
  refine Eq.trans ?_ t
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [project_at _ _ (e.symm z).property,Subtype.coe_eta,e.apply_symm_apply]

theorem Same.mode_eq (k : Same C F G) (s : Supported C w) (D : Set I) :
    mode F w D = mode G w D :=
  Finset.sum_congr rfl fun _ _ => by rw [k _ _ s]

variable [Nontrivial R]

theorem normal (h : Stable C F) : Normal (chart h) :=
  normalized_iff.mpr fun w D => Same.mode_eq
    (show Same C (project (chart h)) F from fun A _ s => recovered h A s) w.property D.val

theorem normal_form :
    Stable C F ↔ ∃! e : Population C R ≃ (shattered C → R),
      Adapted e ∧ Normal e ∧ Same C (project e) F := by
  constructor
  · intro h
    refine ⟨chart h,⟨adapted h,normal h,fun A _ s => recovered h A s⟩,?_⟩
    rintro d ⟨_,n,k⟩
    exact Equiv.ext fun w => funext fun D =>
      ((normalized_iff.mp n) w D).symm.trans (k.mode_eq w.property D.val)
  rintro ⟨e,⟨a,_,k⟩,_⟩
  exact a.stable.transport k

#print axioms Stable.transport
#print axioms normalized_iff
#print axioms Same.mode_eq
#print axioms normal
#print axioms normal_form

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
