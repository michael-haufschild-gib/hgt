import GaloisForLFunctions.HTGeometry.Distinctions.DefaultGeometry
import GaloisForLFunctions.HTGeometry.Distinctions.ExistenceOfErasures
import GaloisForLFunctions.HTGeometry.Distinctions.PositivePieces

/-!
# Deterministic erasures act on populations

Moving each record to a fixed default keeps all population
readings on the retained region. The preimage of each answer
class is empty or a class on the overlap.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {o u : Set I} {f g : Set I → Set I} {P : Set I → Set I → Set I}

theorem block_patch : patch A o S ∈ block entry B T ↔
    o ∈ block entry (B \ A) T ∧ S ∈ block entry (A ∩ B) T := by
  rw [match_iff,match_iff,match_iff]
  constructor
  · intro t
    exact ⟨fun i v => (match_iff.mp (patch_out A o S) i v.2).symm.trans (t i v.1),
      fun i v => (match_iff.mp (patch_in A o S) i v.1).symm.trans (t i v.2)⟩
  intro p i b
  by_cases a : i ∈ A
  · exact (match_iff.mp (patch_in _ _ _) _ a).trans (p.2 _ ⟨a,b⟩)
  exact (match_iff.mp (patch_out _ _ _) _ a).trans (p.1 _ ⟨b,a⟩)

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

theorem send_comp (f g : Set I → Set I) (w : Set I → R) :
    send f (send g w) = send (f ∘ g) w := by
  funext S
  rw [← total_one (send f (send g w)) S,← total_one (send (f ∘ g) w) S,send_total,send_total,send_total]
  rfl

theorem sent (o A B T : Set I) (w : Set I → R) :
    total (send (patch A o) w) (block entry B T) =
      if o ∈ block entry (B \ A) T then total w (block entry (A ∩ B) T) else 0 := by
  rw [send_total]
  have e : patch A o ⁻¹' block entry B T =
      if o ∈ block entry (B \ A) T then block entry (A ∩ B) T else ∅ := by
    ext S
    rw [Set.mem_preimage,block_patch]
    split
    · next a => exact and_iff_right a
    next a => exact iff_of_false (fun p => a p.1) (Set.notMem_empty _)
  rw [e]
  split
  · rfl
  simp [total]

theorem Allowed.sends (a : Allowed C A o) : Erases C A (send (R := R) (patch A o)) := by
  refine ⟨fun _ s => send_supported s a,fun _ _ => send_agree (patch_in _ _) _,
    fun B w v _ _ k T => ?_⟩
  rw [sent,sent,k T]

theorem Center.stable (a : Center C o) :
    Stable C (fun A => send (R := R) (patch A o)) := by
  refine ⟨fun _ => (a _).sends,fun A B l w _ => ?_⟩
  change send (patch A o) (send (patch B o) w) = send (patch B o) w
  rw [send_comp,show patch A o ∘ patch B o = patch B o from
    funext fun S => (patch_self A B o S).trans (by rw [Set.inter_eq_self_of_subset_right l])]

theorem Center.independent (a : Center C o) : Independent C :=
  (stable_exists (R := ℤ)).mp ⟨_,a.stable⟩

#print axioms block_patch
#print axioms send_comp
#print axioms sent
#print axioms Allowed.sends
#print axioms Center.stable
#print axioms Center.independent

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
