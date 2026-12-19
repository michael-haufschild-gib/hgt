import GaloisForLFunctions.HTGeometry.Distinctions.PartialAssignments
import GaloisForLFunctions.HTGeometry.Distinctions.AntipodalGaps

/-!
# One forbidden relation for independent records

Fixing answers, quantifying and negating preserve independence on
finite sets. A failure reduces in three operations to two questions
whose answers are equal up to reversal. All other answers are free.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

/-- A family obtained by restricting what is asked, fixing answers, or negating. -/
inductive Minor (C : Set (Set I)) : Set (Set I) → Prop
  | self : Minor C C
  | all {H : Set (Set I)} (h : Minor C H) (A : Set I) : Minor C (rooms H A)
  | some {H : Set (Set I)} (h : Minor C H) (B : Set I) : Minor C (possible H B)
  | fix {H : Set (Set I)} (h : Minor C H) (D o : Set I) : Minor C (face H D o)
  | neg {H : Set (Set I)} (h : Minor C H) : Minor C Hᶜ

theorem Minor.inherits [Finite I] (m : Minor C H) (p : Independent C) :
    Independent H := by
  induction m with
  | self => exact p
  | all _ A h => exact parallel h A
  | some _ B h => exact possible_preserves h B
  | fix _ D o h => exact face_inherits h (Set.toFinite D) o
  | neg _ h => exact h.flip

/-- The value of either answer determines the other, both values occur. -/
def diagonal (i j : I) (S T : Set I) : Set (Set I) :=
  block entry {i,j} S ∪ block entry {i,j} T

theorem diagonal_iff :
    U ∈ diagonal i j S T ↔
      ((i ∈ U ↔ i ∈ S) ∧ (j ∈ U ↔ j ∈ S)) ∨
      ((i ∈ U ↔ i ∈ T) ∧ (j ∈ U ↔ j ∈ T)) := by
  simp [diagonal,match_iff]

theorem Gap.fix_exterior (g : Gap C S T) :
    face C (toggle T S)ᶜ S = {S,T} := by
  apply Set.Subset.antisymm
  · exact fun V v => g.2.2.2.1 V v.1 (match_toggle.mp v.2)
  rintro _ (rfl|rfl)
  · exact ⟨g.1,fun _ _ => (entry _).refl _⟩
  exact ⟨g.2.1,match_toggle.mpr Set.Subset.rfl⟩

theorem project_two (i j : I) (S T : Set I) :
    possible {S,T} ({i,j} : Set I)ᶜ = diagonal i j S T := by
  ext U
  rw [possible_iff,compl_compl,diagonal,Set.mem_union]
  constructor
  · rintro ⟨_,(rfl|rfl),e⟩
    · exact .inl (fun _ k => (entry _).symm (e _ k))
    exact .inr (fun _ k => (entry _).symm (e _ k))
  rintro (e|e)
  · exact ⟨_,.inl rfl,fun _ k => (entry _).symm (e _ k)⟩
  exact ⟨T,.inr rfl,fun _ k => (entry _).symm (e _ k)⟩

theorem Gap.extract (g : Gap (rooms C A) S T) :
    ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j ∧
      possible (face (rooms C A) (toggle T S)ᶜ S) ({i,j} : Set I)ᶜ =
        diagonal i j S T := by
  have h := g.2.2.2.2
  unfold Set.Subsingleton at h
  push Not at h
  obtain ⟨i,a,j,b,n⟩ := h
  exact ⟨i,a,j,b,n,by rw [g.fix_exterior,project_two]⟩

theorem forbidden [Finite I] (h : ¬Independent C) :
    ∃ S T, ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j ∧ Minor C (diagonal i j S T) := by
  obtain ⟨A,S,T,g⟩ := failure.mp h
  obtain ⟨i,a,j,b,n,e⟩ := g.extract
  refine ⟨S,T,i,a,j,b,n,?_⟩
  rw [← e]
  exact ((Minor.self.all A).fix _ _).some _

#print axioms Minor.inherits
#print axioms diagonal_iff
#print axioms Gap.fix_exterior
#print axioms project_two
#print axioms Gap.extract
#print axioms forbidden

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
