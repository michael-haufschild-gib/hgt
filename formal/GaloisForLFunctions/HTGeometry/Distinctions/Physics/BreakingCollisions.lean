import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ReplicaThreshold
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.AnswerClasses
import GaloisForLFunctions.HTGeometry.Distinctions.DetectingEveryHistory

/-!
# Which added interactions destroy a first collision?

Suppose two different histories of length 2^k collide for the complete
k-body family of independent binary interactions. Their occupied rows
alone determine which other hereditary families preserve the collision.
A family breaks it just when one of its faces separates those rows.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Contrast

variable {X V : Type*} [DecidableEq V] {K : Finset (Finset V)}
  {c : Finset V → ℝ}

/-- Resonance admits a description using only answer agreements on
the face, forgetting which outcome was called yes. -/
theorem resonance_classes [Fintype X] (row : X → Finset V) (z : X → ℤ)
    (hK : Hereditary K) (hc : LinearIndependent ℚ c) :
    finiteTorusCharacterDetuning z (energy K c ∘ row) = 0 ↔
      ∀ s ∈ K, ¬ Detects (reading row) z (s : Set V) := by
  rw [resonance_iff row z K hc]
  constructor
  · intro a s hs h
    obtain ⟨t,b,n⟩ := detects_iff_tally.mp h
    exact n (a t (hK hs b))
  intro a s hs
  exact by_contra fun n => a s hs (detects_iff_tally.mpr ⟨s, Subset.refl s, n⟩)

variable [Fintype V] {k : ℕ} {z : Finset V → ℤ}

/-- Every first nontrivial collision is an extremal population on
k+1 readings, with no repeated copies left after cancellation. -/
theorem first_collision (hc : LinearIndependent ℚ c) (nz : z ≠ 0)
    (hit : ResolvedReplicaDetects (energy (through V k) c) (2 ^ k) z) :
    ∃ s : Finset V, s.card = k + 1 ∧ Tight (reading id) z (s : Set V) ∧
      ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  have zero (t : Finset V) (ht : t.card ≤ k) : tally id z t = 0 :=
    (resonance_iff id z (through V k) hc).mp hit.2 t (mem_through.mpr ht)
  have bal := spectralCharacterBalanced_of_replicaRealizes hit.1
  have bound := spectralCharacterPositiveMass_le_of_replicaRealizes hit.1
  obtain ⟨t,a⟩ : ∃ t, tally id z t ≠ 0 := by
    by_contra! h
    exact nz (all_tallies_zero h)
  obtain ⟨s,_,_,p,b⟩ := small_difference bal a
  have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (b.trans bound)
  have lower : k < s.card := lt_of_not_ge fun l => p (zero s l)
  have size : s.card = k + 1 := by omega
  refine ⟨s,size,tight_at_threshold bal p (fun t h => zero t (by omega)) ?_⟩
  simpa only [size,Nat.add_sub_cancel] using bound

/-- A set of readings distinguishes all currently occupied rows. -/
def Separates (s : Finset V) (U : Set (Finset V)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ s, i ∈ x ↔ i ∈ y) → x = y

/-- **Intervention law.** At the first collision order, signs and
pairings can be discarded when predicting survival in a new family. -/
theorem intervention (hc : LinearIndependent ℚ c) (nz : z ≠ 0)
    (hit : ResolvedReplicaDetects (energy (through V k) c) (2 ^ k) z)
    (hK : Hereditary K) {d : Finset V → ℝ} (hd : LinearIndependent ℚ d) :
    ResolvedReplicaDetects (energy K d) (2 ^ k) z ↔
      ∀ s ∈ K, ¬ Separates s (occupied z) := by
  obtain ⟨_,_,tight,_⟩ := first_collision hc nz hit
  rw [ResolvedReplicaDetects, and_iff_right hit.1,
    show energy K d = energy K d ∘ id from rfl, resonance_classes id z hK hd]
  exact forall_congr' fun s => forall_congr' fun _ => not_congr tight.detects

#print axioms resonance_classes
#print axioms first_collision
#print axioms intervention

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
