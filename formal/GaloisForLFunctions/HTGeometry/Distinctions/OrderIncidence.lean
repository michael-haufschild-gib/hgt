import GaloisForLFunctions.HTGeometry.Distinctions.ChangeDuality

/-!
# Recovering finite changes from the order alone

A point of the change space is a maximal proper visible family,
with the largest family serving as zero. A visible family detects
that change exactly when it is not below the representing point.
This uses no names for the places or for the changes themselves.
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

def zone (D : Set I) := evenFinite I \ {∅,D}

def Point (C M : Set (Set I)) :=
  M ∈ Catalog C ∧
  ∀ Q ∈ Catalog C, M ⊆ Q → Q = M ∨ ∀ R ∈ Catalog C, R ⊆ Q

theorem line_legal (d : D ∈ evenFinite I) : legal ({∅,D} : Set (Set I)) := by
  refine ⟨⟨.inl rfl,?_⟩,?_⟩
  · intro S T i j
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;>
      simp only [toggle_zero,zero_toggle,toggle_same,Set.mem_insert_iff,
        Set.mem_singleton_iff,true_or,or_true]
  intro E e
  rcases Set.mem_insert_iff.mp e with rfl|u
  · exact (evenLinear I).1
  rwa [Set.mem_singleton_iff.mp u]

theorem zone_injective (d : D ∈ evenFinite I) (e : E ∈ evenFinite I)
    (w : zone D = zone E) : D = E := by
  have u := (unique_kernel (line_legal d).2 (line_legal e).2).mp w.le
  have v := (unique_kernel (line_legal e).2 (line_legal d).2).mp w.ge
  have f : E = ∅ ∨ E = D := u (.inr rfl)
  have g : D = ∅ ∨ D = E := v (.inr rfl)
  exact g.elim (fun t => f.elim (fun s => t.trans s.symm) Eq.symm) id

section
variable (h : Completes C) (a : C.Nonempty)
include h a

theorem place (d : D ∈ evenFinite I) : zone D ∈ Catalog C := of_legal h a (line_legal d)

theorem in_bounds (v : M ∈ Catalog C) :
    M ⊆ evenFinite I ∧ ∅ ∉ M := by
  obtain ⟨K,k,_,rfl⟩ := (classification h a).mp v
  exact ⟨Set.sdiff_subset,fun q => q.2 k.1⟩

theorem read (v : M ∈ Catalog C) (D : Set I) :
    M ⊆ zone D ↔ D ∉ M := by
  obtain ⟨l,w⟩ := in_bounds h a v
  refine ⟨fun t k => (t k).2 (.inr rfl),fun t E u => ⟨l u,?_⟩⟩
  rintro (i|i)
  · exact w ((show E = ∅ from i) ▸ u)
  exact t ((show E = D from i) ▸ u)

theorem greatest_zone (v : M ∈ Catalog C) : M ⊆ zone ∅ :=
  (read h a v _).mpr (in_bounds h a v).2

theorem point (d : D ∈ evenFinite I) : Point C (zone D) := by
  refine ⟨place h a d,fun Q q u => ?_⟩
  by_cases g : D ∈ Q
  · right
    intro R r E v
    by_cases m : E = D
    · rwa [m]
    have k := in_bounds h a r
    exact u ⟨k.1 v,fun w => w.elim (fun e => k.2 ((show E = ∅ from e) ▸ v)) m⟩
  exact .inl (Set.Subset.antisymm ((read h a q _).mpr g) u)

theorem points : Point C M ↔ ∃! D : evenFinite I, zone D.val = M := by
  constructor
  · rintro ⟨v,t⟩
    have get : ∃ D : evenFinite I, zone D.val = M := by
      by_cases k : zone ∅ ⊆ M
      · exact ⟨⟨_,(evenLinear _).1⟩,Set.Subset.antisymm k (greatest_zone h a v)⟩
      obtain ⟨D,d,w⟩ := Set.not_subset.mp k
      have m := t _ (place h a d.1) ((read h a v _).mpr w)
      exact ⟨⟨D,d.1⟩,m.resolve_right fun g =>
        (g _ (place h a (evenLinear _).1) d).2 (.inr rfl)⟩
    obtain ⟨D,g⟩ := get
    exact ⟨D,g,fun E w => Subtype.ext
      (zone_injective E.property D.property (w.trans g.symm))⟩
  rintro ⟨D,rfl,_⟩
  exact point h a D.property

end

theorem read_response (p : Bit I) (D : Set I) :
    response p ⊆ zone D ↔ D ∉ response p := by
  refine ⟨fun t k => (t k).2 (.inr rfl),fun t E u => ⟨response_even _ u,?_⟩⟩
  have b := u.2
  change E ∉ span p.obs at b
  rintro (i|i)
  · exact b ((show E = ∅ from i).symm ▸ (span_legal _).1.1)
  exact t ((show E = D from i) ▸ u)

/-- Addition on questions read entirely as incidence with points. -/
theorem add_from_order (h : Completes C) (a : C.Nonempty) (p q r : Bit I) :
    p + q = r ↔ ∀ M, Point C M →
      (response r ⊆ M ↔ (response p ⊆ M ↔ response q ⊆ M)) := by
  constructor
  · rintro rfl _ k
    obtain ⟨D,rfl,_⟩ := (points h a).mp k
    rw [read_response,read_response,read_response,response_add,mem_toggle]
    tauto
  intro w
  apply response_injective
  ext D
  by_cases d : D ∈ evenFinite I
  · have k := w _ (point h a d)
    rw [read_response,read_response,read_response] at k
    rw [response_add,mem_toggle]
    tauto
  exact iff_of_false (fun t => d (response_even _ t)) (fun t => d (response_even _ t))

#print axioms zone_injective
#print axioms read
#print axioms point
#print axioms points
#print axioms read_response
#print axioms add_from_order

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
