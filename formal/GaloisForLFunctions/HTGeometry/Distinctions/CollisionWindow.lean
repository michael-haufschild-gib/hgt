import GaloisForLFunctions.HTGeometry.Distinctions.NoIntermediateSize
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.BreakingCollisions

/-!
# An interval with no new observable collisions

In a full k-body model every resolved order from the
first collision through the last order below three halves
of it gives the very same relation set. An exact record
can already tell which interventions remove any of them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Physics

open Finset Contrast Contrast.Gap

variable {V U X : Type*} [DecidableEq V] [Fintype V]
  {c d : Finset V → ℝ} {K : Finset (Finset V)}
  {z : Finset V → ℤ} {k m n : ℕ} {s t : Finset V}


/-- No selection of at most k sites detects a difference. -/
def hidden (V : Type*) [DecidableEq V] [Fintype V] (k : ℕ) (z : Finset V → ℤ) :=
  Quiet (reading id) z (k+1)

theorem all_sites (z : Finset V → ℤ) : SeparateOn (reading id) (occupied z) :=
  fun x _ y _ h => Finset.ext fun i => h i

theorem hidden_iff : hidden V k z ↔ ∀ t : Finset V, t.card ≤ k → tally id z t = 0 := by
  constructor
  · intro h a b
    exact by_contra fun t => h _ a.finite_toSet (by rw [Set.ncard_coe_finset]; omega)
      (detects_iff_tally.mpr ⟨_,Subset.refl a,t⟩)
  intro h B f p g
  rw [← f.coe_toFinset,Set.ncard_coe_finset] at p
  rw [← f.coe_toFinset] at g
  obtain ⟨t,l,n⟩ := detects_iff_tally.mp g
  exact n (h _ ((card_le_card l).trans (Nat.le_of_lt_succ p)))

theorem hidden_balanced (h : hidden V k z) : SpectralCharacterBalanced z :=
  (tally_empty id z).symm.trans (hidden_iff.mp h ∅ (by rw [card_empty]; exact Nat.zero_le _))

theorem hidden_resonance (h : LinearIndependent ℚ c) :
    finiteTorusCharacterDetuning z (energy (through V k) c) = 0 ↔ hidden V k z := by
  rw [show energy (through V k) c = energy (through V k) c ∘ id from rfl,
    resonance_iff id z _ h,hidden_iff]
  simp only [mem_through]

theorem height_test (h : LinearIndependent ℚ c) :
    ResolvedReplicaDetects (energy (through V k) c) m z ↔
      hidden V k z ∧ spectralCharacterPositiveMass z ≤ m := by
  rw [ResolvedReplicaDetects,hidden_resonance h]
  exact ⟨fun t => ⟨t.2,spectralCharacterPositiveMass_le_of_replicaRealizes t.1⟩,fun t =>
    ⟨spectralCharacterReplicaRealizes_of_balanced_of_positiveMass_le
      (hidden_balanced t.1) t.2,t.1⟩⟩

theorem collision_gap (u : hidden V k z) (n : z ≠ 0) :
    spectralCharacterPositiveMass z = 2^k ∨ 3*2^k ≤ 2*spectralCharacterPositiveMass z := by
  have l := Quiet.gap u (all_sites _) n
  rw [volume,variation_balanced (hidden_balanced u),pow_succ] at l
  omega

theorem first_window (h : LinearIndependent ℚ c) (a : 2^k ≤ m) (b : 2*m < 3*2^k) :
    ResolvedReplicaDetects (energy (through V k) c) m =
      ResolvedReplicaDetects (energy (through V k) c) (2^k) := by
  funext z
  apply propext
  rw [height_test h,height_test h]
  refine and_congr_right fun u => ⟨fun e => ?_,fun l => l.trans a⟩
  by_cases p : z = 0
  · simp [p,spectralCharacterPositiveMass]
  exact ((collision_gap u p).resolve_right (by omega)).le

theorem throughout (h : LinearIndependent ℚ c) (b : 2*m < 3*2^k) (n : z ≠ 0)
    (g : ResolvedReplicaDetects (energy (through V k) c) m z) :
    ∃ s : Finset V, s.card = k+1 ∧ Tight (reading id) z (s : Set V) ∧
      ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  have u := (height_test h).mp g
  have l := collision_gap u.1 n
  exact first_collision h n ((height_test h).mpr ⟨u.1,by omega⟩)

theorem window_intervention (h : LinearIndependent ℚ c) (b : 2*m < 3*2^k) (n : z ≠ 0)
    (g : ResolvedReplicaDetects (energy (through V k) c) m z)
    (hK : Hereditary K) (hd : LinearIndependent ℚ d) :
    ResolvedReplicaDetects (energy K d) m z ↔ ∀ s ∈ K, ¬ Separates s (occupied z) := by
  obtain ⟨_,_,t,_⟩ := throughout h b n g
  rw [ResolvedReplicaDetects,and_iff_right g.1,show energy K d = energy K d ∘ id from rfl,
    resonance_classes id z hK hd]
  exact forall_congr' fun _ => forall_congr' fun _ => not_congr t.detects


#print axioms all_sites
#print axioms hidden_iff
#print axioms hidden_balanced
#print axioms hidden_resonance
#print axioms height_test
#print axioms collision_gap
#print axioms first_window
#print axioms throughout
#print axioms window_intervention

end Physics

end GaloisForLFunctions.HTGeometry.Distinctions
