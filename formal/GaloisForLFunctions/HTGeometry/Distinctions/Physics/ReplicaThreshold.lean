import GaloisForLFunctions.HTGeometry.Distinctions.Physics.InteractionFamilies

/-!
# The first excess in the survival-fidelity moments

At order m the completed time average reaches its permutation floor
precisely when every nonempty visible face occurs. Thus for all binary
interactions up to order k on more than k sites, with independent
coefficients, the first strict excess occurs at exactly 2^k copies.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Fixed-order rigidity is equivalent to the absence of every nonzero
character in the resolved record at that same order. -/
theorem rigid_iff (E : X → ℝ) (m : ℕ) :
    ReplicaRigidAt E m ↔ ∀ z, ResolvedReplicaDetects E m z → z = 0 := by
  constructor
  · rintro h z ⟨⟨p,q,hp,hq,e⟩,k⟩
    have g : z = replicaMultiplicityCharacter p q := funext e
    rw [g, finiteTorusCharacterDetuning_replicaMultiplicityCharacter] at k
    have a := h p (mem_piAntidiag.mpr ⟨hp,fun x _ => mem_univ x⟩)
      q (mem_piAntidiag.mpr ⟨hq,fun x _ => mem_univ x⟩) (sub_eq_zero.mp k)
    funext x
    rw [e x,a,sub_self, Pi.zero_apply]
  intro h p hp q hq eq
  have a : replicaMultiplicityCharacter p q = 0 := by
    refine h _ ⟨⟨p,q,(mem_piAntidiag.mp hp).1,(mem_piAntidiag.mp hq).1,
      fun _ => rfl⟩,?_⟩
    rw [finiteTorusCharacterDetuning_replicaMultiplicityCharacter,eq,sub_self]
  funext x
  have b := congrFun a x
  change (p x : ℤ) - (q x : ℤ) = 0 at b
  omega

variable {V : Type*} [DecidableEq V] [Fintype V]
  {K : Finset (Finset V)} {c w : Finset V → ℝ}

/-- All visible faces are necessary, and for a hereditary family they
are sufficient for attaining the floor. -/
theorem floor_iff (hK : Hereditary K) (hc : LinearIndependent ℚ c)
    (hw : ∀ x, 0 < w x) (m : ℕ) :
    fidelityReplicaCollisionMass w (energy K c) m = fidelityReplicaPermutationFloor w m ↔
      ∀ s, Visible m s → s ∈ K := by
  rw [fidelityReplicaCollisionMass_eq_floor_iff hw, rigid_iff]
  constructor
  · intro h s hs
    by_contra n
    have a := h _ ((detects_contrast hs K hc).mpr n)
    have b := congrFun a s
    simp [contrast] at b
  intro h z hz
  have a := (resolved_table id z m hK hc).mp hz
  apply all_tallies_zero
  intro s
  by_contra n
  obtain ⟨t,_,ne,p,l⟩ := small_difference
    (spectralCharacterBalanced_of_replicaRealizes a.1) n
  have v : Visible m t :=
    ⟨ne,l.trans (spectralCharacterPositiveMass_le_of_replicaRealizes a.1)⟩
  exact p (a.2 t (h t v) v)

/-- The complete family of interactions using at most k sites. -/
def through (V : Type*) [DecidableEq V] [Fintype V] (k : ℕ) : Finset (Finset V) :=
  univ.filter fun s => s.card ≤ k

@[simp] theorem mem_through {s : Finset V} {k : ℕ} :
    s ∈ through V k ↔ s.card ≤ k := by simp [through]

theorem hereditary_through (V : Type*) [DecidableEq V] [Fintype V] (k : ℕ) :
    Hereditary (through V k) := by
  intro s t a b
  exact mem_through.mpr ((card_le_card b).trans (mem_through.mp a))

theorem hereditary_full (V : Type*) [DecidableEq V] [Fintype V] :
    Hereditary (univ : Finset (Finset V)) := fun _ _ _ _ => mem_univ _

/-- A single missing (k+1)-face provides the first separating probe. -/
theorem visible_through {k : ℕ} (hk : k < Fintype.card V) (m : ℕ) :
    (∀ s, Visible m s → s ∈ through V k) ↔ m < 2 ^ k := by
  constructor
  · intro h
    by_contra! n
    have l : k + 1 ≤ (univ : Finset V).card := by rwa [card_univ]
    obtain ⟨s,a⟩ := powersetCard_nonempty.mpr l
    have eq := (mem_powersetCard.mp a).2
    have vis : Visible m s := by
      refine ⟨card_pos.mp (by omega), ?_⟩
      simpa only [eq,Nat.add_sub_cancel] using n
    have b := mem_through.mp (h s vis)
    omega
  rintro h s ⟨_,bound⟩
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (bound.trans_lt h)
  exact mem_through.mpr (by omega)

/-- Complete resolved order-m data agree with those of a full
independent model exactly below the exponential threshold. -/
theorem full_record_iff {k : ℕ} (hk : k < Fintype.card V)
    (hc : LinearIndependent ℚ c) {d : Finset V → ℝ} (hd : LinearIndependent ℚ d)
    (m : ℕ) :
    ResolvedReplicaDetects (energy (through V k) c) m =
      ResolvedReplicaDetects (energy univ d) m ↔ m < 2 ^ k := by
  rw [same_record_iff (hereditary_through _ _) (hereditary_full _) hc hd,
    ← visible_through hk]
  simp only [mem_univ, iff_true]

/-- The first strict scalar excess agrees with the first possible
difference of the full resolved records, for every positive weighting. -/
theorem strict_excess_iff {k : ℕ} (hk : k < Fintype.card V)
    (hc : LinearIndependent ℚ c) (hw : ∀ x, 0 < w x) (m : ℕ) :
    fidelityReplicaPermutationFloor w m <
      fidelityReplicaCollisionMass w (energy (through V k) c) m ↔ 2 ^ k ≤ m := by
  rw [lt_iff_le_and_ne, and_iff_right (fidelityReplicaCollisionMass_floor_le hw _ _),
    ne_comm, Ne, floor_iff (hereditary_through _ _) hc hw, visible_through hk, not_lt]

/-- Exact completed-time law, including the endpoint of the plateau. -/
theorem survival_floor_iff {k : ℕ} (hk : k < Fintype.card V)
    (hc : LinearIndependent ℚ c) (hw : ∀ x, 0 < w x) (m : ℕ) :
    Tendsto (finiteSpectralSurvivalFidelityMean w (energy (through V k) c) m)
      atTop (𝓝 (fidelityReplicaPermutationFloor w m : ℂ)) ↔ m < 2 ^ k := by
  have h := finiteSpectralSurvivalFidelityMean_tendsto_collisionMass
    w (energy (through V k) c) m
  rw [← visible_through hk, ← floor_iff (hereditary_through V k) hc hw]
  exact ⟨fun a => Complex.ofReal_injective (tendsto_nhds_unique h a),
    fun e => by rwa [← e]⟩

#print axioms rigid_iff
#print axioms floor_iff
#print axioms full_record_iff
#print axioms strict_excess_iff
#print axioms survival_floor_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
