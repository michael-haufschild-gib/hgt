import GaloisForLFunctions.HTGeometry.Distinctions.WhenARecordDeterminesItsPermutation

/-!
# How the operation on records acts on points

The formula for the product at points is forced by the two translations of samples to the reference population. Agreement in all contexts controls the ambiguity even for repeated items.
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

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

open Incomplete

theorem record_minimum_iff [Finite X] :
    MinimumPoints M B ↔ ∃ p : X → X, Keeps M p ∧ B = record M p :=
  ⟨MinimumPoints.presented,by rintro ⟨p,l,rfl⟩; exact record_minimum l⟩

theorem record_value (M : Set (Set X)) (p : X → X) (S T : Set X) :
    two S T ∈ record M p ↔ S ∪ p '' T ∈ M := by
  change project p '' two S T ∈ M ↔ _
  rw [two,Set.image_union,project_left,project_right]

theorem translate_record (M : Set (Set X)) (p : X → X) :
    Translate (record M p) false true (Set.image p) := by
  intro S
  apply profiles.mpr
  intro V
  change project p '' (port false '' (p '' S) ∪ V) ∈ M ↔
    project p '' (port true '' S ∪ V) ∈ M
  rw [Set.image_union,Set.image_union,project_left,project_right]

theorem Then.evaluates [Finite X] (h : Then M (record M p) (record M q) B) :
    B = record M (p ∘ q) := by
  obtain ⟨K,⟨t,a,b⟩,rfl⟩ := h
  have l := (minimum_iff none).mp t
  have u := (translate_record M p).promote l a
  have w := (translate_record M q).promote l b
  apply pair_test.mpr
  intro S U
  have v := (u (q '' U)).trans (w U)
  rw [record_value,Set.image_comp,Set.union_comm,← profiles.mp v,
    ← Set.image_union,l.1 (some false),Set.union_comm]

/-- The map-level formula is forced on the whole domain of point-minimum
observations, including when an observation has several presentations. -/
theorem record_product [Finite X] (h : Keeps M p) (t : Keeps M q) :
    Then M (record M p) (record M q) B ↔ B = record M (p ∘ q) := by
  refine ⟨Then.evaluates,fun b => ?_⟩
  obtain ⟨C,v,_⟩ := (unique_product _ _ _).mp
    ⟨(record_minimum h).minimum false,(record_minimum t).minimum true⟩
  rw [b,← v.evaluates]
  exact v

theorem record_square [Finite X] (h : Keeps M p) (t : Keeps M q) :
    Compatible M (record M p) (record M q) ↔ record M (p ∘ q) = record M (q ∘ p) := by
  rw [common_result]
  exact ⟨by
    rintro ⟨_,u,v⟩
    exact u.evaluates.symm.trans v.evaluates,
    fun l => ⟨_,(record_product h t).mpr rfl,(record_product t h).mpr l⟩⟩

theorem record_commute [Finite X] (s : Separate M) (h : Keeps M p) (t : Keeps M q) :
    Compatible M (record M p) (record M q) ↔ p ∘ q = q ∘ p := by
  rw [record_square h t]
  exact ⟨record_unique s,congrArg _⟩

theorem same_record [Finite X] (h : Keeps M p) (t : Keeps M q) :
    record M p = record M q ↔ ∀ x, point M (p x) = point M (q x) := by
  constructor
  · intro b x
    have w := record_point M p (port true x)
    rw [b] at w
    exact (record_iff.mpr t false).reflects_points _ _
      (w.trans (record_point M q (port true x)).symm)
  intro b
  apply record_of_points (record_iff.mpr h)
  intro x
  have a := (minimum_iff false).mp ((record_minimum h).minimum false)
  have e := ((a.1 false).equal (a.2 false)).mpr (b x).symm
  rw [Set.image_singleton,Set.image_singleton] at e
  exact e.trans (record_point M p (port true x))

#print axioms record_minimum_iff
#print axioms record_value
#print axioms translate_record
#print axioms Then.evaluates
#print axioms record_product
#print axioms record_square
#print axioms record_commute
#print axioms same_record

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
