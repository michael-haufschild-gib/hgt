import GaloisForLFunctions.HTGeometry.Distinctions.CoordinatesOfErasures

/-!
# All coherent systems from changes of coordinates

A chart is adapted if the readings on each region correspond
exactly to the coordinates indexed by its subregions. In any
adapted chart erasure is coordinate truncation. Every coherent
system is obtained this way.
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

def Adapted (e : Population C R ≃ (shattered C → R)) :=
  ∀ (w v : Population C R) (A : Set I), Agree w.val v.val A ↔
    ∀ D : shattered C, D.val ⊆ A → e w D = e v D

def mask (A : Set I) (z : shattered C → R) (D : shattered C) :=
  if D.val ⊆ A then z D else 0

omit [Fintype I] in
theorem mask_product (A B : Set I) (z : shattered C → R) :
    mask A (mask B z) = mask (A ∩ B) z := by
  ext D
  have l : D.val ⊆ A ∩ B ↔ D.val ⊆ A ∧ D.val ⊆ B :=
    ⟨fun t => ⟨t.trans Set.inter_subset_left,t.trans Set.inter_subset_right⟩,fun t =>
      Set.subset_inter t.1 t.2⟩
  by_cases h : D.val ⊆ A <;> simp [mask,l,h]

def project (e : Population C R ≃ (shattered C → R)) (A : Set I) (w : Set I → R) :=
  if s : Supported C w then (e.symm (mask A (e ⟨w,s⟩))).val else 0

omit [Fintype I] in
theorem project_at (e : Population C R ≃ (shattered C → R)) (A : Set I) (s : Supported C w) :
    project e A w = (e.symm (mask A (e ⟨w,s⟩))).val := dif_pos s

theorem Adapted.erases (a : Adapted e) (A : Set I) : Erases C A (project e A) := by
  constructor
  · intro w s
    rw [project_at e A s]
    exact Subtype.property _
  constructor
  · intro w s
    rw [project_at e A s]
    refine (a _ ⟨_,s⟩ A).mpr fun D k => ?_
    rw [e.apply_symm_apply]
    exact if_pos k
  intro B w v s t g
  rw [project_at _ _ s,project_at _ _ t]
  refine (a _ _ B).mpr fun D l => ?_
  rw [e.apply_symm_apply,e.apply_symm_apply,mask,mask]
  split
  · next k => exact (a ⟨_,s⟩ ⟨_,t⟩ _).mp g _ (Set.subset_inter k l)
  rfl

theorem Adapted.stable (a : Adapted e) : Stable C (project e) := by
  refine ⟨a.erases,fun A B l w s => ?_⟩
  rw [project_at e B s,project_at e A (Subtype.property _)]
  simp only [Subtype.coe_eta,e.apply_symm_apply,mask_product,Set.inter_eq_self_of_subset_right l]

variable [Nontrivial R]

theorem adapted (h : Stable C F) : Adapted (chart h) := by
  intro w v A
  rw [h.test w.property v.property]
  exact ⟨fun t D => t _ D.property,fun t _ d => t ⟨_,d⟩⟩

theorem in_chart (h : Stable C F) (A : Set I) (s : Supported C w) :
    chart h ⟨_,(h.1 A).1 _ s⟩ = mask A (chart h ⟨w,s⟩) :=
  funext fun D => h.visible s A D.val

theorem recovered (h : Stable C F) (A : Set I) (s : Supported C w) :
    project (chart h) A w = F A w := by
  rw [project_at _ _ s,← in_chart h A s,Equiv.symm_apply_apply]

#print axioms mask_product
#print axioms Adapted.erases
#print axioms Adapted.stable
#print axioms adapted
#print axioms in_chart
#print axioms recovered

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
