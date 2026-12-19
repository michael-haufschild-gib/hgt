import GaloisForLFunctions.HTGeometry.Distinctions.ValuesOfMixedSamples

/-!
# All admissible mixed-sample values

An exhaustive reference population is equivalent to a unique assignment of values preserving binary joins. The joint mark records their colours. Stability amounts to preservation of arbitrary joins.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {z w : Set Y → Closed M} {U' V' : Set Y}

theorem Joins.agree (h : Joins g z) (l : z U' = z V') :
    profile (painted z) U' = profile (painted z) V' := by
  apply profiles.mpr
  intro W
  change (z (U' ∪ W)).val ∈ M ↔ (z (V' ∪ W)).val ∈ M
  rw [h,h,l]

theorem Based.presents (l : Based g a z) :
    Presents M (painted z) a := by
  intro S
  change (z (a '' S)).val ∈ M ↔ S ∈ M
  rw [l,colour]

theorem Joins.value (h : Joins g z) (l : Based g a z) :
    Value (painted z) a z :=
  fun U => h.agree (by rw [l,back])

theorem Joins.is_copy (h : Joins g z) (t : Symmetry M e)
    (m : ∀ S, z (b '' S) = e (close g S)) :
    Presents M (painted z) b ∧ Exhausts (painted z) b := by
  constructor
  · intro S
    change (z (b '' S)).val ∈ M ↔ S ∈ M
    rw [m,t.2,colour]
  intro U
  refine ⟨(e.symm (z U)).val,h.agree ?_⟩
  rw [m,back,Equiv.apply_symm_apply]

/-- The complete classification including records without any assumption
of stability under infinite replacements. -/
theorem all_values (g : Complete M) :
    Presents M N a ∧ Exhausts N a ↔
      ∃! z : Set Y → Closed M, Joins g z ∧ Based g a z ∧ N = painted z := by
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨z,w,_⟩ := evaluation g h t
    refine ⟨z,⟨w.joins g h,w.based g h,w.paint h⟩,?_⟩
    rintro f ⟨l,m,n⟩
    exact Value.unique g h (n.symm ▸ l.value m) w
  rintro ⟨z,⟨t,h,rfl⟩,_⟩
  exact ⟨h.presents,(t.value h).exhausts⟩

def AllJoins (z : Set Y → Closed M) :=
  ∀ (A : Set (Set Y)) (R : Closed M), z (⋃₀ A) ≤ R ↔ ∀ U ∈ A, z U ≤ R

theorem Value.below (g : Complete M) (h : Presents M N a) (t : Value N a z)
    (d : Complete N) :
    z U' ≤ z V' ↔ U' ⊆ hull N V' := by
  have b := h.comparison (S := (z U').val) (T := (z V').val) t.exhausts g
  rw [back,back,← combine (t U') (t V'),← t V',d.union_le] at b
  exact b

theorem Value.every_join (g : Complete M) (h : Presents M N a) (t : Value N a z)
    (d : Complete N) : AllJoins z := by
  intro A R
  have l : z (a '' R.val) = R := (t.based g h _).trans (back _ _)
  rw [← l]
  simp only [t.below g h d,Set.sUnion_subset_iff]

theorem AllJoins.singletons (l : AllJoins z) (R : Closed M) :
    z U' ≤ R ↔ ∀ y ∈ U', z {y} ≤ R := by
  have k := l ((fun y => ({y} : Set Y)) '' U') R
  rw [atoms] at k
  exact k.trans ⟨fun f _ m => f _ ⟨_,m,rfl⟩,by rintro f _ ⟨y,m,rfl⟩;exact f y m⟩

theorem Value.complete_iff (g : Complete M) (h : Presents M N a) (t : Value N a z) :
    Complete N ↔ AllJoins z := by
  refine ⟨t.every_join g h,fun l => stable_iff.mp ?_⟩
  intro A B e
  have lower {A B : Set (Set Y)} (q : profile N '' A ⊆ profile N '' B) :
      z (⋃₀ A) ≤ z (⋃₀ B) := by
    apply (l _ _).mpr
    intro S s
    obtain ⟨T,b,r⟩ := q ⟨S,s,rfl⟩
    rw [← (t.states g h).mpr r]
    exact (l B _).mp le_rfl _ b
  exact (t.states g h).mp (le_antisymm (lower e.le) (lower e.ge))

#print axioms Joins.agree
#print axioms Based.presents
#print axioms Joins.value
#print axioms Joins.is_copy
#print axioms all_values
#print axioms Value.below
#print axioms Value.every_join
#print axioms AllJoins.singletons
#print axioms Value.complete_iff

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
