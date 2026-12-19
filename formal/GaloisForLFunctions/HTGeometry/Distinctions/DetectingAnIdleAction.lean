import GaloisForLFunctions.HTGeometry.Distinctions.SameExperimentalAction

/-!
# Determinism and composition have the same source

The decisive test asks only whether any proposal is
indistinguishable from doing nothing. Passing it forces
single outputs and a unique two-stage operation. Each
of those conclusions forces the test in turn.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}


def Detects (r : Set (Sample X Z) → W) :=
  ∀ D, SameAction r D (point id) → D = point id

theorem UniqueLaw.detects (t : UniqueLaw r) : Detects r :=
  fun D => unique_law.mp t _ D (allows_unit _)

theorem Adequate.same_twins (h : Adequate r) :
    SameAction r (twins (family r)) (point id) := by
  apply h.action_iff.mpr
  intro i x
  rw [point,Set.image_singleton]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x,fun _ => rfl,rfl⟩,?_⟩
  rintro _ ⟨y,t,rfl⟩
  exact (t i).symm

theorem Detects.faithful (l : Detects r) (h : Adequate r) : Faithful (family r) := by
  intro x y t
  have k : y ∈ twins (family r) x := t
  rw [l _ h.same_twins] at k
  exact (show y = x from k).symm

theorem Detects.unique_outputs (l : Detects r) (h : Adequate r) : UniqueOutputs r := by
  apply h.unique_outputs.mpr
  rcases isEmpty_or_nonempty X with p|p
  · exact .inl p
  refine .inr ⟨?_,l.faithful h⟩
  rcases isEmpty_or_nonempty (decoded r) with n|n
  · obtain ⟨x⟩ := p
    have e := l (fun _ => ∅) (h.action_iff.mpr (fun i => isEmptyElim i))
    have z : x ∈ (∅ : Set X) := (congrFun e x).symm ▸ (Set.mem_singleton x)
    exact z.elim
  exact n

theorem UniqueOutputs.faithful (t : UniqueOutputs r) (h : Adequate r) :
    Faithful (family r) := by
  rcases h.unique_outputs.mp t with l|l
  · exact fun x => l.elim x
  exact l.2

theorem UniqueOutputs.law (t : UniqueOutputs r) (h : Adequate r) : UniqueLaw r := by
  apply unique_law.mpr
  intro D E d s
  obtain ⟨p,rfl⟩ := t _ d
  obtain ⟨q,rfl⟩ := t _ (s.allows d)
  exact congrArg point (funext fun x => t.faithful h _ _ (h.point_iff.mp s x))

theorem Adequate.origins (h : Adequate r) :
    (Detects r ↔ UniqueOutputs r) ∧ (UniqueOutputs r ↔ UniqueLaw r) ∧
    (UniqueLaw r ↔ Detects r) :=
  ⟨⟨fun p => p.unique_outputs h,fun p => (p.law h).detects⟩,
    ⟨fun p => p.law h,fun p => p.detects.unique_outputs h⟩,
    ⟨UniqueLaw.detects,fun p => (p.unique_outputs h).law h⟩⟩

theorem UniqueLaw.outcome (h : UniqueLaw r) (a : Allows r D) (b : Allows r E) :
    After r D E K ↔ K = thenApply D E :=
  ⟨fun t => (h D E a b).unique t (twice _ _ _),fun e => e.symm ▸ twice _ _ _⟩

theorem UniqueLaw.compatible (h : UniqueLaw r) (a : Allows r (point p))
    (b : Allows r (point q)) :
    Compatible r (point p) (point q) ↔ p ∘ q = q ∘ p := by
  refine ⟨fun ⟨K,t,l⟩ => ?_,fun e => ⟨_,after_point _ _ _,?_⟩⟩
  · exact point_injective (((h _ _ a b).unique (after_point _ _ _) t).trans
      ((h _ _ b a).unique l (after_point _ _ _)))
  rw [e]
  exact after_point _ _ _

#print axioms UniqueLaw.detects
#print axioms Adequate.same_twins
#print axioms Detects.faithful
#print axioms Detects.unique_outputs
#print axioms UniqueOutputs.faithful
#print axioms UniqueOutputs.law
#print axioms Adequate.origins
#print axioms UniqueLaw.outcome
#print axioms UniqueLaw.compatible

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
