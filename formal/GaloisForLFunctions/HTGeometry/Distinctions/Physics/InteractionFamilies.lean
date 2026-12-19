import GaloisForLFunctions.HTGeometry.Distinctions.Physics.CubeTests
import GaloisForLFunctions.HTGeometry.ResolvedRecurrenceRelationCompletenessLaw
import GaloisForLFunctions.HTGeometry.ArithmeticTemporalRankInstability

/-!
# Exact replica resolution of overlapping interaction families

A face contributes an energy precisely on rows answering yes throughout
that face. For independent coefficients a signed history resonates exactly
when every supplied face has equal joint counts on both sides. In a
hereditary family, an order-m probe can test only the faces of size d
with 2^(d-1) ≤ m. Every such face has a separating probe on the full cube.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {X V : Type*} [DecidableEq V]

/-- Sum of joint binary interaction energies. The empty face adds a constant. -/
def energy (K : Finset (Finset V)) (c : Finset V → ℝ) (x : Finset V) : ℝ :=
  ∑ s ∈ K, if s ⊆ x then c s else 0

/-- A family contains all subfaces of each supplied face. -/
def Hereditary (K : Finset (Finset V)) : Prop :=
  ∀ ⦃s t⦄, s ∈ K → t ⊆ s → t ∈ K

/-- Nonconstant faces whose individual contrast fits in m copies. -/
def Visible (m : ℕ) (s : Finset V) : Prop :=
  s.Nonempty ∧ 2 ^ (s.card - 1) ≤ m

variable {K L : Finset (Finset V)} {c d : Finset V → ℝ}

/-- Detuning on any answer table decomposes into signed joint counts. -/
theorem detuning_table [Fintype X] (row : X → Finset V) (z : X → ℤ)
    (K : Finset (Finset V)) (c : Finset V → ℝ) :
    finiteTorusCharacterDetuning z (energy K c ∘ row) =
      ∑ s ∈ K, (tally row z s : ℚ) • c s := by
  simp only [finiteTorusCharacterDetuning, Function.comp_apply, energy, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Rat.smul_def, Rat.cast_intCast, tally, Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : s ⊆ row x <;> simp [h]

/-- Resonance for independent coefficients amounts to equality of all
joint counts read by the family. -/
theorem resonance_iff [Fintype X] (row : X → Finset V) (z : X → ℤ)
    (K : Finset (Finset V)) (hc : LinearIndependent ℚ c) :
    finiteTorusCharacterDetuning z (energy K c ∘ row) = 0 ↔
      ∀ s ∈ K, tally row z s = 0 := by
  rw [detuning_table]
  constructor
  · intro h s hs
    have e := linearIndependent_iff'.mp hc K (fun t => (tally row z t : ℚ)) h s hs
    exact_mod_cast e
  intro h
  exact sum_eq_zero fun s hs => by rw [h s hs, Int.cast_zero, zero_smul]

/-- Heredity lets us discard every higher count simultaneously. -/
theorem resolved_table [Fintype X] (row : X → Finset V) (z : X → ℤ) (m : ℕ)
    (hK : Hereditary K) (hc : LinearIndependent ℚ c) :
    ResolvedReplicaDetects (energy K c ∘ row) m z ↔
      SpectralCharacterReplicaRealizes m z ∧ ∀ s ∈ K, Visible m s → tally row z s = 0 := by
  rw [ResolvedReplicaDetects, resonance_iff row z K hc]
  refine ⟨fun h => ⟨h.1, fun s a _ => h.2 s a⟩, fun h => ⟨h.1, ?_⟩⟩
  intro s hs
  by_contra n
  obtain ⟨t, sub, ne, p, l⟩ := small_difference
    (spectralCharacterBalanced_of_replicaRealizes h.1) n
  exact p (h.2 t (hK hs sub)
    ⟨ne, l.trans (spectralCharacterPositiveMass_le_of_replicaRealizes h.1)⟩)

variable [Fintype V]

omit [DecidableEq V] in
/-- These coefficient tables occur arbitrarily near every real table,
simultaneously for every choice of family. -/
theorem independent_near (c : Finset V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Finset V → ℝ, LinearIndependent ℚ d ∧ ∀ s, dist (d s) (c s) < ε := by
  let e := Fintype.equivFin (Finset V)
  obtain ⟨y, a, b⟩ := exists_linearIndependent_close _ (c ∘ e.symm) ε hε
  exact ⟨y ∘ e, a.comp e e.injective, fun s => by simpa using b (e s)⟩

/-- Independent coefficients can be fixed once for all interaction families. -/
theorem exists_independent (V : Type*) [Fintype V] :
    ∃ c : Finset V → ℝ, LinearIndependent ℚ c := by
  classical
  obtain ⟨c,h,_⟩ := independent_near (V := V) 0 (by norm_num : (0:ℝ) < 1)
  exact ⟨c,h⟩

/-- Each alternating cube tests its own coefficient exclusively. -/
theorem contrast_detuning (K : Finset (Finset V)) (c : Finset V → ℝ) (s : Finset V) :
    finiteTorusCharacterDetuning (contrast s) (energy K c) =
      if s ∈ K then (-1 : ℝ) ^ s.card * c s else 0 := by
  rw [show energy K c = energy K c ∘ id from rfl, detuning_table]
  simp only [tally_contrast, Rat.smul_def, Rat.cast_intCast]
  simp [ite_mul, sum_ite_eq']

/-- The prescribed cube is realizable at every order above its sharp height. -/
theorem contrast_realizes {s : Finset V} {m : ℕ} (hs : Visible m s) :
    SpectralCharacterReplicaRealizes m (contrast s) :=
  spectralCharacterReplicaRealizes_of_balanced_of_positiveMass_le
    (contrast_balanced hs.1) (by rw [contrast_mass hs.1]; exact hs.2)

/-- Missing faces are identified by the resonant cubes. This direction
works without closure under subfaces. -/
theorem detects_contrast {s : Finset V} {m : ℕ} (hs : Visible m s)
    (K : Finset (Finset V)) (hc : LinearIndependent ℚ c) :
    ResolvedReplicaDetects (energy K c) m (contrast s) ↔ s ∉ K := by
  rw [ResolvedReplicaDetects, and_iff_right (contrast_realizes hs), contrast_detuning]
  by_cases h : s ∈ K
  · simp [h, hc.ne_zero s]
  simp [h]

/-- **Exact resolution theorem.** Equality of the entire resolved
order-m records is equivalent to equality of their visible faces. -/
theorem same_record_iff (hK : Hereditary K) (hL : Hereditary L)
    (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d) (m : ℕ) :
    ResolvedReplicaDetects (energy K c) m = ResolvedReplicaDetects (energy L d) m ↔
      ∀ s, Visible m s → (s ∈ K ↔ s ∈ L) := by
  constructor
  · intro h s hs
    apply not_iff_not.mp
    rw [← detects_contrast hs K hc, ← detects_contrast hs L hd, h]
  intro agree
  funext z
  apply propext
  rw [show energy K c = energy K c ∘ id from rfl,
    show energy L d = energy L d ∘ id from rfl, resolved_table id z m hK hc,
    resolved_table id z m hL hd]
  exact and_congr_right fun _ =>
    ⟨fun a s hs v => a s ((agree s v).mpr hs) v, fun a s hs v =>
      a s ((agree s v).mp hs) v⟩

#print axioms detuning_table
#print axioms resonance_iff
#print axioms resolved_table
#print axioms independent_near
#print axioms contrast_detuning
#print axioms detects_contrast
#print axioms same_record_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
