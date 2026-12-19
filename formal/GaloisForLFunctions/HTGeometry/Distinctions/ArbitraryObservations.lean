import GaloisForLFunctions.HTGeometry.Distinctions.OverlapEquations

/-!
# Universal positive gluing on arbitrary records and views

A finite collection of integer tables suffices. Test just whether
each nonzero nonnegative balanced table on the list admits one
record inside its occupied answers. The criterion does not depend
on the nontrivial ordered group used for counting.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

open Balance

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

variable {z : Set I → Set I → R} {E F : Set (Set I × Set I)}

def Passes (C H : Set (Set I)) :=
  ∀ y ∈ probes (equations C H), Qualifies (equations C H) y →
    CommonPoint C H (expose '' used y)

theorem Passes.glue (h : Passes C H) : PositiveGlue C H R := by
  apply meets_iff.mpr
  intro z k p u
  have t := table_used k.1
  rw [← t,Set.image_nonempty] at u
  have s := (consistent k.1).mp k
  have b (i : H × C) : 0 ≤ table C H z i := p _ i.1.property _
  obtain ⟨y,d,q,l⟩ := positive_probe s b u
  rw [← t]
  exact (h y d q).mono (Set.image_mono l)

omit [Fintype I] [IsOrderedAddMonoid R] in
theorem records_positive {x : H × C → R} (p : ∀ i, 0 ≤ x i) (a : A ∈ H) :
    Positive (recordsOf x A) := by
  intro T
  rw [recordsOf,dif_pos a,expand]
  split
  · exact p _
  exact le_rfl

def possible (C H : Set (Set I)) (R : Type*) [AddCommGroup R] [LinearOrder R] :=
  {E | ∃ z : Set I → Set I → R, Compatible C H z ∧ (∀ A ∈ H, Positive (z A)) ∧
    footprint H z = E}

omit [IsOrderedAddMonoid R] in
theorem realize_table {x : H × C → R} (s : Balanced (equations C H) x)
    (p : ∀ i, 0 ≤ x i) : expose '' used x ∈ possible C H R := by
  have t (B) (b : B ∈ H) := records_supported x b
  refine ⟨recordsOf x,(consistent t).mpr ?_,fun _ a => records_positive p a,?_⟩
  · rw [read_table]; exact s
  rw [← table_used t,read_table]

theorem occupation_patterns [Nontrivial R] :
    E ∈ possible C H R ↔ ∃ D, Covered (equations C H) D ∧ expose '' D = E := by
  constructor
  · rintro ⟨z,k,p,rfl⟩
    refine ⟨_,(exact_support (R := R)).mp ?_,table_used k.1⟩
    exact ⟨_,(consistent k.1).mp k,fun i => p _ i.1.property _,rfl⟩
  rintro ⟨D,e,rfl⟩
  obtain ⟨x,t,p,rfl⟩ := (exact_support (R := R)).mpr e
  exact realize_table t p

theorem finite_gluing [Nontrivial R] :
    PositiveGlue C H R ↔ Passes C H := by
  refine ⟨fun g y _ q => ?_,Passes.glue⟩
  obtain ⟨x,t,p,e⟩ := q.realize (R := R)
  obtain ⟨z,k,b,m⟩ := realize_table t p
  rw [← e,← m]
  exact meets_iff.mp g z k b (by rw [m,e,Set.image_nonempty]; exact q.2.2)

theorem same_groups [Nontrivial R] :
    PositiveGlue C H R ↔ PositiveGlue C H ℤ :=
  finite_gluing.trans finite_gluing.symm

theorem obstruction [Nontrivial R] :
    ¬ PositiveGlue C H R ↔ ∃ y ∈ probes (equations C H),
      Qualifies (equations C H) y ∧ ¬CommonPoint C H (expose '' used y) := by
  rw [finite_gluing,Passes]
  simp only [not_forall,exists_prop]

#print axioms Passes.glue
#print axioms realize_table
#print axioms occupation_patterns
#print axioms finite_gluing
#print axioms same_groups
#print axioms obstruction

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
