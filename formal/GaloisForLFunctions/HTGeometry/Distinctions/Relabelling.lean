import GaloisForLFunctions.HTGeometry.Distinctions.LeastInformation

/-!
# From a symmetry of experiments to relabelling the readings

Preserving which questions agree on their least changes singles
out exactly the coordinate permutations, whenever at least three
places are available. The equivalence is unique.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

variable (h : Completes C) (a : C.Nonempty) (b : Completes B) (u : B.Nonempty)
  (f : FamilyOrder C ≃o FamilyOrder B)

def shadow (h : Completes C) (a : C.Nonempty) (x : FamilyOrder C) : Setoid I :=
  ((full_order h a).mp (show least x.val ∈ smallCatalog C from ⟨_,x.property,rfl⟩)).choose

theorem shadow_spec (x : FamilyOrder C) : least x.val = edges (shadow h a x) :=
  ((full_order h a).mp (show least x.val ∈ smallCatalog C from ⟨_,x.property,rfl⟩)).choose_spec.1

def sectionOf (r : Setoid I) : FamilyOrder C := ⟨largest r,of_legal h a (span_legal r)⟩

theorem shadow_section (r : Setoid I) : shadow h a (sectionOf h a r) = r :=
  edges_injective ((shadow_spec h a _).symm.trans (least_largest r))

theorem shadow_question (p : Bit I) : shadow h a (ask h a p) = p.obs :=
  edges_injective ((shadow_spec h a _).symm.trans (least_response p))

def onOrder (r : Setoid I) : Setoid J :=
  shadow b u (f (sectionOf h a r))

theorem on_shadow (k : Respects f) (x : FamilyOrder C) :
    onOrder h a b u f (shadow h a x) = shadow b u (f x) := by
  apply edges_injective
  rw [onOrder,← shadow_spec,← shadow_spec,← k]
  exact (least_largest _).trans (shadow_spec h a x).symm

theorem onOrder_le (k : Respects f) (r s : Setoid I) :
    onOrder h a b u f r ≤ onOrder h a b u f s ↔ r ≤ s := by
  rw [← edges_le,onOrder,onOrder,← shadow_spec,← shadow_spec,
    least_le_iff h a b u f ((respects_iff h a b u f).mp k)]
  change least (largest s) ⊆ least (largest r) ↔ _
  rw [least_largest,least_largest,edges_le]

def shadowIso (k : Respects f) : Setoid I ≃o Setoid J :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff _ (onOrder_le h a b u f k)) (by
    intro r
    obtain ⟨x,t⟩ := f.surjective (sectionOf b u r)
    exact ⟨shadow h a x,(on_shadow h a b u f k x).trans (by rw [t,shadow_section])⟩)

theorem on_readings (k : Respects f) (p : Bit I) :
    shadowIso h a b u f k p.obs = (onQuestions h a b u f p).obs := by
  change onOrder h a b u f p.obs = _
  rw [← shadow_question h a p,on_shadow h a b u f k,← maps_question,shadow_question]

def Relabels (T : Change I ≃+ Change J) (e : J ≃ I) :=
  ∀ d, (T d).val = e ⁻¹' d.val

theorem original {k : Respects f} {e : J ≃ I}
    (l : shadowIso h a b u f k = Maps.reindex e) :
    Relabels (induced h a b u f) e := by
  intro d
  ext j
  have t : onQuestions h a b u f (Bit.cut {e j}) = Bit.cut {j} := by
    apply Bit.ext
    intro x y
    rw [← on_readings h a b u f k,l,Maps.reindex_apply]
    change questionOf {e j} (e x) (e y) ↔ questionOf {j} x y
    simp only [asks,Set.mem_singleton_iff,e.injective.eq_iff]
  have w := pairing h a b u f (Bit.cut {e j}) d
  rw [t,at_singleton (onChanges h a b u f d).property,at_singleton d.property] at w
  exact w

theorem relabels_short {T : Change I ≃+ Change J} {e : J ≃ I} (k : Relabels T e) :
    ShortPreserving T := by
  intro d
  have n := Set.ncard_image_of_injective (e ⁻¹' d.val) e.injective
  rw [Set.image_preimage_eq _ e.surjective] at n
  rw [k,n]

theorem relabels_unique [Nontrivial J] (t : Third J)
    {T : Change I ≃+ Change J} {e g : J ≃ I} (l : Relabels T e) (k : Relabels T g) :
    e = g := by
  apply Equiv.ext
  intro j
  by_contra n
  obtain ⟨z,p,q⟩ := t j (e.symm (g j))
  have v : e j ≠ e z := fun eq => p (e.injective eq).symm
  have w : g j ≠ e z := fun r => q (e.apply_eq_iff_eq_symm_apply.mp r.symm)
  have i := Set.ext_iff.mp ((l (Change.link _ _)).symm.trans
    (k (Change.link (e j) (e z)))) j
  rw [Change.link_val v,Set.mem_preimage,Set.mem_preimage] at i
  exact (i.mp (.inl rfl)).elim (fun r => n r.symm) w

theorem coordinate_iff [Nontrivial J] (t : Third J) :
    Respects f ↔ ∃! e : J ≃ I, Relabels (induced h a b u f) e := by
  constructor
  · intro k
    obtain ⟨e,l⟩ := (Maps.rigid t).2 (shadowIso h a b u f k)
    exact ⟨e,original h a b u f l.symm,fun _ i =>
      relabels_unique t i (original h a b u f l.symm)⟩
  rintro ⟨e,m,_⟩
  exact (respects_iff h a b u f).mpr (relabels_short m)

#print axioms shadow_spec
#print axioms on_shadow
#print axioms shadowIso
#print axioms on_readings
#print axioms original
#print axioms relabels_short
#print axioms relabels_unique
#print axioms coordinate_iff

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
