import GaloisForLFunctions.HTGeometry.Distinctions.Physics.HereditaryLocality
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.BreakingCollisions

/-!
# When a scalar return moment keeps every change in the record

If the new spectrum only removes resonances at the given order, equality
of a single positive-weight completed moment forces equality of the whole
resolved record at that order. This applies to all nested independent
interaction families, including sparse ones with missing subfaces.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {X : Type*} [Fintype X] {E F w : X → ℝ} {m : ℕ}

private def term (w E : X → ℝ) (m : ℕ) (p q : X → ℕ) :=
  if ResolvedReplicaDetects E m (replicaMultiplicityCharacter p q) then
    fidelityReplicaMultiplicityWeight w p q else 0

variable [DecidableEq X]

private theorem mass_terms (w E : X → ℝ) (m : ℕ) :
    fidelityReplicaCollisionMass w E m =
      ∑ p ∈ univ.piAntidiag m, ∑ q ∈ univ.piAntidiag m, term w E m p q := by
  rw [← fidelityReplicaResonantMass_eq_collisionMass]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  have r : SpectralCharacterReplicaRealizes m (replicaMultiplicityCharacter p q) :=
    ⟨p,q,(mem_piAntidiag.mp hp).1,(mem_piAntidiag.mp hq).1,fun _ => rfl⟩
  by_cases a : replicaMultiplicityEnergy E p = replicaMultiplicityEnergy E q <;>
    simp [term,ResolvedReplicaDetects,r,finiteTorusCharacterDetuning_replicaMultiplicityCharacter,
      sub_eq_zero,a]

/-- Under one-sided resonance inclusion there is no cancellation
between lost and gained collisions. Every strict loss contributes. -/
theorem scalar_comparison (hw : ∀ x, 0 < w x)
    (sub : ∀ z, ResolvedReplicaDetects F m z → ResolvedReplicaDetects E m z) :
    fidelityReplicaCollisionMass w F m ≤ fidelityReplicaCollisionMass w E m ∧
    (fidelityReplicaCollisionMass w F m = fidelityReplicaCollisionMass w E m ↔
      ResolvedReplicaDetects F m = ResolvedReplicaDetects E m) := by
  let A := (univ : Finset X).piAntidiag m
  have mono (p q : X → ℕ) : term w F m p q ≤ term w E m p q := by
    unfold term
    by_cases b : ResolvedReplicaDetects F m (replicaMultiplicityCharacter p q)
    · rw [if_pos b,if_pos (sub _ b)]
    rw [if_neg b]
    split
    · exact (fidelityReplicaMultiplicityWeight_pos hw p q).le
    exact le_rfl
  have row (p : X → ℕ) (_ : p ∈ A) :
      (∑ q ∈ A, term w F m p q) ≤ ∑ q ∈ A, term w E m p q :=
    sum_le_sum fun q _ => mono p q
  rw [mass_terms,mass_terms]
  refine ⟨sum_le_sum row,?_,?_⟩
  · intro eq
    have h := (sum_eq_sum_iff_of_le row).mp eq
    funext z
    apply propext
    refine ⟨sub z,fun a => ?_⟩
    obtain ⟨p,q,hp,hq,hz⟩ := a.1
    have zdef : z = replicaMultiplicityCharacter p q := funext hz
    subst z
    have pA : p ∈ A := mem_piAntidiag.mpr ⟨hp, fun x _ => mem_univ x⟩
    have qA : q ∈ A := mem_piAntidiag.mpr ⟨hq, fun x _ => mem_univ x⟩
    have e := (sum_eq_sum_iff_of_le (s := A) (fun v _ => mono p v)).mp (h p pA) q qA
    by_contra n
    rw [term,term,if_neg n,if_pos a] at e
    exact (fidelityReplicaMultiplicityWeight_pos hw p q).ne e
  intro eq
  unfold term
  rw [eq]

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : Finset (Finset V)}
  {c d W : Finset V → ℝ}

/-- Adding independent terms can only destroy previously exact relations. -/
theorem detector_subset (h : K ⊆ L) (hc : LinearIndependent ℚ c)
    (hd : LinearIndependent ℚ d) (m : ℕ) (z : Finset V → ℤ)
    (a : ResolvedReplicaDetects (energy L d) m z) :
    ResolvedReplicaDetects (energy K c) m z :=
  ⟨a.1,(resonance_iff id z K hc).mpr
    fun s t => (resonance_iff id z L hd).mp a.2 s (h t)⟩

/-- An exact scalar test valid without hereditary closure. -/
theorem moment_drop (h : K ⊆ L) (hc : LinearIndependent ℚ c)
    (hd : LinearIndependent ℚ d) (hw : ∀ x, 0 < W x) (m : ℕ) :
    fidelityReplicaCollisionMass W (energy L d) m <
      fidelityReplicaCollisionMass W (energy K c) m ↔ ∃ s ∈ L, Exposes K m s := by
  have q := scalar_comparison hw (detector_subset h hc hd m)
  rw [lt_iff_le_and_ne, and_iff_right q.1, Ne, q.2]
  constructor
  · intro n
    by_contra f
    apply n
    funext z
    apply propext
    refine ⟨detector_subset h hc hd m z,fun a => ⟨a.1,(resonance_iff id z L hd).mpr ?_⟩⟩
    intro s b
    exact by_contra fun k => f ⟨s,b,z,a.1,(resonance_iff id z K hc).mp a.2,k⟩
  rintro ⟨s,b,z,r,a,n⟩ eq
  have hit : ResolvedReplicaDetects (energy K c) m z := ⟨r,(resonance_iff id z K hc).mpr a⟩
  rw [← eq] at hit
  exact n ((resonance_iff id z L hd).mp hit.2 s b)

/-- With all subfaces present, the first strict scalar drop and the
first resolved change have precisely the same threshold. -/
theorem hereditary_moment_drop (hK : Hereditary K) (hL : Hereditary L) (h : K ⊆ L)
    (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (hw : ∀ x, 0 < W x) (m : ℕ) :
    fidelityReplicaCollisionMass W (energy L d) m <
      fidelityReplicaCollisionMass W (energy K c) m ↔
      ∃ s ∈ L, s ∉ K ∧ Visible m s := by
  rw [moment_drop h hc hd hw]
  constructor
  · rintro ⟨s,a,b⟩
    obtain ⟨t,l,n,v⟩ := (exposes_iff_visible hK m s).mp b
    exact ⟨t,hL a l,n,v⟩
  rintro ⟨s,a,b,v⟩
  exact ⟨s,a,(exposes_iff_visible hK m s).mpr ⟨s,Subset.refl _,b,v⟩⟩

/-- At the first excess order a drop is witnessed by a single added
reading family separating the support of an old collision. -/
theorem first_drop_from_support {k : ℕ} (hL : Hereditary L) (h : through V k ⊆ L)
    (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (hw : ∀ x, 0 < W x) :
    fidelityReplicaCollisionMass W (energy L d) (2 ^ k) <
      fidelityReplicaCollisionMass W (energy (through V k) c) (2 ^ k) ↔
      ∃ z, z ≠ 0 ∧ ResolvedReplicaDetects (energy (through V k) c) (2 ^ k) z ∧
        ∃ s ∈ L, Separates s (Contrast.occupied z) := by
  rw [moment_drop h hc hd hw]
  constructor
  · rintro ⟨s,a,z,r,b,n⟩
    have nz : z ≠ 0 := by
      rintro rfl
      simp [tally] at n
    have hit : ResolvedReplicaDetects (energy (through V k) c) (2 ^ k) z :=
      ⟨r,(resonance_iff id z _ hc).mpr b⟩
    refine ⟨z,nz,hit,?_⟩
    by_contra! f
    have q := (intervention hc nz hit hL hd).mpr f
    exact n ((resonance_iff id z L hd).mp q.2 s a)
  rintro ⟨z,nz,hit,s,a,b⟩
  by_contra f
  refine (intervention hc nz hit hL hd).mp ?_ s a b
  refine ⟨hit.1,(resonance_iff id z L hd).mpr ?_⟩
  intro t u
  exact by_contra fun n => f ⟨t,u,z,hit.1,(resonance_iff id z _ hc).mp hit.2,n⟩

#print axioms scalar_comparison
#print axioms detector_subset
#print axioms moment_drop
#print axioms hereditary_moment_drop
#print axioms first_drop_from_support

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
