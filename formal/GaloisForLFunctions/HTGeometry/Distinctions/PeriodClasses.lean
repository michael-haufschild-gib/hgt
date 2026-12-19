import GaloisForLFunctions.HTGeometry.Distinctions.FiniteSeparation
import GaloisForLFunctions.HTGeometry.Distinctions.ParityFrames

/-!
# Reconstructing partitions and the largest compatible answer

Taking just minimal changes gives the full order of partitions.
For fixed minimal changes there is a largest possible family of
detectable changes. It is the union of the parity detections on
all unions of blocks.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

variable {r s : Setoid I}

def legal (K : Set (Set I)) := Linear K ∧ K ⊆ evenFinite I

def orth (S : Set I) := {D ∈ evenFinite I | Even (S ∩ D).ncard}

def span (r : Setoid I) :=
  {D ∈ evenFinite I | ∀ S : Set I, r ≤ questionOf S → Even (S ∩ D).ncard}

theorem legal.finite (k : legal K) (D : Set I) (d : D ∈ K) : D.Finite := (k.2 d).1

theorem orth_legal (S : Set I) : legal (orth S) := by
  refine ⟨⟨⟨(evenLinear I).1,by rw [Set.inter_empty,Set.ncard_empty]; exact ⟨0,rfl⟩⟩,
    ?_⟩,fun _ u => u.1⟩
  rintro D E ⟨d,a⟩ ⟨e,b⟩
  refine ⟨(evenLinear I).2 d e,?_⟩
  rw [inter_toggle,toggle_even (d.1.subset Set.inter_subset_right)
    (e.1.subset Set.inter_subset_right)]
  exact iff_of_true a b

theorem orth_pair (S : Set I) (i j : I) :
    toggle {i} {j} ∈ orth S ↔ questionOf S i j := by
  by_cases n : i = j
  · subst j
    rw [toggle_same]
    exact iff_of_true (orth_legal S).1.1 ((questionOf S).refl _)
  rw [Maps.singleton_sum n]
  have w : Maps.Short ({i,j} : Set I) := .inr ⟨i,j,n,rfl⟩
  exact (and_iff_right (pair_even n)).trans ((w.parity S).trans (Maps.together_pair _ i j))

theorem orth_partition (S : Set I) : partition (orth S) = questionOf S :=
  Setoid.ext fun i j => (partition_iff (orth_legal S).1 _ _).trans (orth_pair S i j)

theorem span_legal (r : Setoid I) : legal (span r) := by
  refine ⟨⟨⟨(evenLinear I).1,fun S _ => (orth_legal S).1.1.2⟩,?_⟩,fun _ u => u.1⟩
  rintro D E ⟨d,a⟩ ⟨e,b⟩
  exact ⟨(evenLinear I).2 d e,fun S t =>
    ((orth_legal S).1.2 (show D ∈ orth S from ⟨d,a S t⟩) ⟨e,b S t⟩).2⟩

theorem span_partition (r : Setoid I) : partition (span r) = r := by
  apply Setoid.ext
  intro i j
  rw [partition_iff (span_legal r).1]
  refine ⟨fun g => by_contra fun n => ?_,fun a => ?_⟩
  · exact separates n ((orth_pair _ _ _).mp ⟨g.1,g.2 _ (recognizes r i)⟩)
  exact ⟨((orth_pair _ _ _).mpr (recognizes r i a)).1,
    fun _ t => ((orth_pair _ _ _).mpr (t a)).2⟩

theorem partition_le_cut (k : legal K) (a : S ∈ annihilator K) :
    partition K ≤ questionOf S := by
  apply Setoid.le_def.mpr
  intro i j v
  have t := (partition_iff k.1 _ _).mp v
  exact (orth_pair S i j).mp ⟨k.2 t,a _ t⟩

theorem partition_mono (k : Linear K) (l : Linear L) (a : K ⊆ L) :
    partition K ≤ partition L :=
  Setoid.le_def.mpr fun {_ _} v => (partition_iff l _ _).mpr (a ((partition_iff k _ _).mp v))

theorem adjunction (k : legal K) : span r ⊆ K ↔ r ≤ partition K := by
  refine ⟨fun v => ?_,fun h _ d => (double k.1 k.finite d.1.1).mpr ?_⟩
  · have t := partition_mono (span_legal r).1 k.1 v
    rwa [span_partition] at t
  exact fun _ t => d.2 _ (h.trans (partition_le_cut k t))


theorem binary_lower (k : Linear K) (a : questionOf S ≤ partition K) :
    orth S ⊆ K := by
  intro D d
  have t := toggle_even (d.1.1.inter_of_left S) (d.1.1.subset (Set.sdiff_subset (t := S)))
  rw [toggle_parts] at t
  have m : Even (D ∩ S).ncard := by rw [Set.inter_comm]; exact d.2
  have u : D ∩ S ∈ K :=
    internal k ⟨d.1.1.inter_of_left _,m⟩ fun x g y p =>
      a ((asks S x y).mpr (iff_of_true g.2 p.2))
  have v : D \ S ∈ K :=
    internal k ⟨d.1.1.subset Set.sdiff_subset,(t.mp d.1.2).mp m⟩ fun x g y p =>
      a ((asks S x y).mpr (iff_of_false g.2 p.2))
  exact toggle_parts D S ▸ k.2 u v

theorem span_eq_orth (S : Set I) : span (questionOf S) = orth S :=
  Set.Subset.antisymm (fun _ d => ⟨d.1,d.2 _ le_rfl⟩)
    (binary_lower (span_legal _).1 (span_partition _).ge)

#print axioms orth_partition
#print axioms span_partition
#print axioms partition_le_cut
#print axioms adjunction
#print axioms binary_lower
#print axioms span_eq_orth

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
