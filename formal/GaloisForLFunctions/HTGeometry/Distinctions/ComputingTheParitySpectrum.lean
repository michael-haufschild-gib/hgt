import GaloisForLFunctions.HTGeometry.Distinctions.ReversiblePartialParityTransforms

/-!
# A fast transform for the canonical spectrum

Updating the lower half at each address bit computes all upper sums in the binary field. An intermediate address can only add members from the axes already processed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

variable {S T : Set X} {i j : X} {o : X → Option Bool}

/-- All supersets that can be reached by activating coordinates in L. -/
def reach (L : List X) (S T : Set X) :=
  S ⊆ T ∧ ∀ x ∈ T, x ∈ S ∨ x ∈ L

theorem at_start : reach [] S T ↔ T = S := by
  refine ⟨fun h => Set.Subset.antisymm (fun x b => ?_) h.1,?_⟩
  · exact (h.2 x b).elim id (fun l => (List.not_mem_nil l).elim)
  rintro rfl
  exact ⟨Set.Subset.rfl,fun _ b => .inl b⟩

theorem present (h : i ∈ S) (L : List X) :
    reach (i :: L) S T ↔ reach L S T := by
  refine ⟨fun l => ⟨l.1,fun x b => ?_⟩,fun l => ⟨l.1,fun x b => ?_⟩⟩
  · rcases l.2 x b with p|p
    · exact .inl p
    rcases List.mem_cons.mp p with rfl|u
    · exact .inl h
    exact .inr u
  exact (l.2 x b).imp_right fun u => List.mem_cons.mpr (.inr u)

theorem split_reach (i : X) (L : List X) (S T : Set X) :
    reach (i :: L) S T ↔ reach L S T ∨ reach L (insert i S) T := by
  constructor
  · intro h
    by_cases t : i ∈ T
    · refine .inr ⟨Set.insert_subset_iff.mpr ⟨t,h.1⟩,fun x b => ?_⟩
      rcases h.2 x b with p|p
      · exact .inl (.inr p)
      exact (List.mem_cons.mp p).imp_left fun e => .inl e
    refine .inl ⟨h.1,fun x b => ?_⟩
    rcases h.2 x b with p|p
    · exact .inl p
    rcases List.mem_cons.mp p with rfl|u
    · exact (t b).elim
    exact .inr u
  rintro (h|h)
  · exact ⟨h.1,fun x b => (h.2 x b).imp_right fun u => List.mem_cons.mpr (.inr u)⟩
  refine ⟨(Set.insert_subset_iff.mp h.1).2,fun x b => ?_⟩
  rcases h.2 x b with (e|s)|p
  · exact .inr (List.mem_cons.mpr (.inl e))
  · exact .inl s
  exact .inr (List.mem_cons.mpr (.inr p))

theorem cross_missing (h : i ∉ S) : cross i S = insert i S := by
  apply Set.ext
  intro x
  by_cases a : x = i
  · subst x
    simp [cross_at,h]
  simp [cross_other a,a]

theorem reach_add {L : List X} (b : i ∉ S) (n : i ∉ L) (T : Set X) (a : ZMod 2) :
    (if reach (i :: L) S T then a else 0) =
      (if reach L S T then a else 0) + (if reach L (insert i S) T then a else 0) := by
  have w : reach L S T → ¬reach L (insert i S) T :=
    fun l t => (l.2 i (t.1 (.inl rfl))).elim b n
  by_cases h : reach L S T
  · simp [split_reach,h,w h]
  simp [split_reach,h]

def upper (X : Type*) := fun _ : X => some false

variable [Fintype X]

theorem sweep_upper (f : Set X → ZMod 2) (L : List X) (h : L.Nodup) (S : Set X) :
    sweep (upper X) L f S = ∑ T, if reach L S T then f T else 0 := by
  induction L generalizing S with
  | nil =>
    simp only [sweep,List.foldr_nil,at_start,Finset.sum_ite_eq',mem_univ,if_true]
  | cons i L ih =>
    obtain ⟨n,g⟩ := List.nodup_cons.mp h
    change axis (upper X) i (sweep (upper X) L f) S = _
    by_cases b : i ∈ S
    · have a : ¬active (upper X) i S := by simp [active,upper,b]
      simp only [axis,if_neg a,present b,ih g]
    have a : active (upper X) i S := by simp [active,upper,b]
    rw [axis,if_pos a,cross_missing b,ih g,ih g,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => (reach_add b n T (f T)).symm

def zeta (f : Set X → ZMod 2) (S : Set X) :=
  ∑ T : Set X, if S ⊆ T then f T else 0

theorem formula (f : Set X → ZMod 2) :
    sweep (upper X) univ.toList f = zeta f := by
  funext S
  rw [sweep_upper _ _ (Finset.nodup_toList _),zeta]
  exact Finset.sum_congr rfl fun T _ => by simp [reach,Finset.mem_toList]

theorem zeta_twice (f : Set X → ZMod 2) : zeta (zeta f) = f := by
  rw [← formula,← formula,inverse_sweep]

#print axioms at_start
#print axioms present
#print axioms split_reach
#print axioms cross_missing
#print axioms reach_add
#print axioms sweep_upper
#print axioms formula
#print axioms zeta_twice

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
