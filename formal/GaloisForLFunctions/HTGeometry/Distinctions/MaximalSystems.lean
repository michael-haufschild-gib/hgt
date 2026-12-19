import GaloisForLFunctions.HTGeometry.Distinctions.IndispensableQuestions

/-!
# Maximal simultaneously observable systems

On finite sets the maximal selections of unary changes correspond
bijectively to minimal separating families of unnamed questions.
The inverse detects two-valued copies directly in the changes.
The characterization by individual extensions works on every set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}

def Facet (M : Set (X → X)) := M ∈ complex X ∧ ∀ N, M ⊆ N → N ∈ complex X → N ⊆ M

theorem Facet.closed (h : Facet M) : maps (tests M) = M :=
  Set.Subset.antisymm (h.2 _ (contains M) (Separates.face h.1)) (contains M)

theorem Facet.single (h : Facet M) (f : X → X) :
    f ∈ M ↔ insert f M ∈ complex X := by
  constructor
  · exact fun m => down h.1 fun _ k => k.elim (fun e => e.symm ▸ m) id
  exact fun t => h.2 _ (Set.subset_insert _ _) t (Or.inl rfl)

theorem facet_iff : Facet M ↔ M ∈ complex X ∧
    ∀ f ∉ M, ∃ x y, x ≠ y ∧ ∀ p ∈ tests M, ¬ p.obs x y → ¬ reads f p := by
  constructor
  · intro h
    refine ⟨h.1,fun f m => ?_⟩
    by_contra t
    apply m
    apply (h.single f).mpr
    intro x y u
    by_contra n
    exact t ⟨x,y,n,fun p b w e =>
      w (u p (fun _ k => k.elim (fun l => l.symm ▸ e) (b _)))⟩
  rintro ⟨h,t⟩
  refine ⟨h,fun N l v f k => ?_⟩
  by_contra m
  obtain ⟨x,y,n,q⟩ := t _ m
  exact n (v x y fun p b => by_contra fun w => q _ (test_anti l b) w (b _ k))

theorem Basis.facet (b : Basis B) : Facet (maps B) := by
  refine ⟨b.1.face,fun N l h => (contains N).trans (map_anti ?_)⟩
  rw [← b.recover]
  exact necessary h (l.trans (contains N))

theorem complete_iff : Facet M ∧ Separates (required M) ↔
    ∃ B, Basis B ∧ maps B = M := by
  constructor
  · rintro ⟨t,h⟩
    have l := necessary (show Separates (tests M) from t.1) (contains M)
    have e := t.2 _ ((contains M).trans (map_anti l)) h.face
    have k := Set.Subset.antisymm e ((contains M).trans (map_anti l))
    exact ⟨_,⟨h,fun _ m => exposed_iff.mpr (by rwa [k])⟩,k⟩
  rintro ⟨_,h,rfl⟩
  exact ⟨h.facet,by rw [h.recover]; exact h.1⟩

theorem unique_basis (b : Basis B) (c : Basis C) : maps B = maps C ↔ B = C :=
  ⟨fun e => b.recover.symm.trans ((congrArg required e).trans c.recover),
    fun e => congrArg maps e⟩

theorem minimal_inside (a : Separates B) (t : B.Finite) : ∃ C ⊆ B, Basis C := by
  let H := {C | C ⊆ B ∧ Separates C}
  have f : H.Finite := t.finite_subsets.subset fun _ u => u.1
  obtain ⟨C,⟨l,h⟩,m⟩ := f.exists_minimal ⟨B,Set.Subset.rfl,a⟩
  exact ⟨C,l,basis_iff.mpr ⟨h,fun _ d s => m ⟨d.trans l,s⟩ d⟩⟩

theorem extend_finite [Finite X] (m : M ∈ complex X) : ∃ B, Basis B ∧ M ⊆ maps B := by
  letI : Finite (Bit X) := Finite.of_surjective Bit.cut Bit.covers
  obtain ⟨C,l,h⟩ := minimal_inside m (Set.toFinite _)
  exact ⟨C,h,incidence.mpr l⟩

theorem classification [Finite X] : Facet M ↔ ∃! B, Basis B ∧ maps B = M := by
  constructor
  · intro t
    obtain ⟨B,b,l⟩ := extend_finite t.1
    have e := Set.Subset.antisymm (t.2 _ l b.1.face) l
    exact ⟨B,⟨b,e⟩,fun _ g => (unique_basis g.1 b).mp (g.2.trans e.symm)⟩
  rintro ⟨_,⟨h,rfl⟩,_⟩
  exact h.facet

def all_facets (X : Type*) [Finite X] :
    {B : Set (Bit X) // Basis B} ≃ {M : Set (X → X) // Facet M} where
  toFun b := ⟨maps b.val,b.property.facet⟩
  invFun m := ⟨required m.val,by
    obtain ⟨B,⟨b,h⟩,_⟩ := classification.mp m.property
    rw [← h,b.recover]; exact b⟩
  left_inv b := Subtype.ext b.property.recover
  right_inv m := by
    apply Subtype.ext
    change maps (required m.val) = m.val
    obtain ⟨B,⟨b,h⟩,_⟩ := classification.mp m.property
    rw [← h,b.recover]

#print axioms Facet.closed
#print axioms facet_iff
#print axioms Basis.facet
#print axioms complete_iff
#print axioms unique_basis
#print axioms extend_finite
#print axioms classification
#print axioms all_facets

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
