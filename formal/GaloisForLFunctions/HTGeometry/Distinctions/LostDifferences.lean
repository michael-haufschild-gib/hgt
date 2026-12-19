import GaloisForLFunctions.HTGeometry.Distinctions.PredictionEquations

/-!
# The exact information lost by arbitrary changes

Intersect the linear consequences of every possible allocation
of erasure and transmission. Its two-point differences are exactly
the pairs which no predicting question can tell apart. The same
construction computes every parity constraint on the joint answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {L M : Set (Set X)} {U V : Set X}

def forced (F : I → X → X) (A : Set I) :=
  {D | ∀ B, D ∈ hull (rows F A B)}

theorem forced_linear (F : I → X → X) (A : Set I) : Linear (forced F A) :=
  ⟨fun _ => (hull_linear _).1,fun _ _ p q B => (hull_linear _).2 (p B) (q B)⟩

theorem tested_hull (h : ∀ D ∈ M, Set.Finite D) (v : U.Finite) :
    U ∈ hull M ↔ ∀ P, M ⊆ vanishes P → U ∈ vanishes P := by
  refine ⟨fun u _ k => hull_le (vanishes_linear _) k u,fun t => ?_⟩
  apply (Experiments.double (hull_linear M) (fun _ u => hull_finite h u) v).mpr
  intro P p
  exact (t P fun _ d => ⟨h _ d,p _ (into_hull d)⟩).2

theorem forced_iff (u : U.Finite) :
    U ∈ forced F A ↔ ∀ P ∈ questions F A, Even (P ∩ U).ncard := by
  constructor
  · intro d P p
    obtain ⟨B,b⟩ := spaces.mp p
    exact (hull_le (vanishes_linear _) b (d B)).2
  intro k B
  exact (tested_hull (fun _ => rows_finite) u).mpr fun P q =>
    ⟨u,k P (spaces.mpr ⟨B,q⟩)⟩

theorem forced_pair : contrast x y ∈ forced F A ↔ answer F A x = answer F A y := by
  rw [forced_iff (contrast_fin _ _),same_answer]
  exact ⟨fun t P p => (mask_two P _ _).mp ⟨contrast_fin _ _,t _ p⟩,
    fun t P p => ((mask_two P _ _).mpr (t _ p)).2⟩

theorem linear_test :
    Observable F A ↔ ∀ x y, x ≠ y → ∃ B, contrast x y ∉ hull (rows F A B) := by
  constructor
  · exact fun o _ _ n => by_contra fun k =>
      n (o (forced_pair.mp fun _ => by_contra fun t => k ⟨_,t⟩))
  intro g x y h
  by_contra n
  obtain ⟨B,b⟩ := g x y n
  exact b (forced_pair.mpr h B)

def lost (F : I → X → X) (A : Set I) : Setoid X := Setoid.ker (answer F A)

theorem lost_iff : lost F A x y ↔ contrast x y ∈ forced F A := forced_pair.symm

theorem unavoidable (p : P ∈ questions F A) (t : lost F A x y) :
    x ∈ P ↔ y ∈ P := same_answer.mp t _ p

theorem evolves (a : i ∈ A) (t : lost F A x y) : lost F A (F i x) (F i y) :=
  same_answer.mpr fun _ p => predicts_iff.mp (p _ a) _ _ (unavoidable p t)

theorem quotient_maximal {J : Type*} {Y : J → Type*} (q : X → (j : J) → Y j)
    (p : ∀ j, ∀ S : Set (Y j), {x | q x j ∈ S} ∈ questions F A) (t : lost F A x y) :
    q x = q y :=
  funext fun j => (show q y j = q x j from (unavoidable (p j {q x j}) t).mp rfl).symm

#print axioms forced_linear
#print axioms tested_hull
#print axioms forced_iff
#print axioms forced_pair
#print axioms linear_test
#print axioms evolves
#print axioms quotient_maximal

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
