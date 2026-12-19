import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ModelMembership
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ReplicaThreshold

/-!
# Sharp locality tests without spectral genericity

The cost of deciding membership in a hereditary model is governed by
its largest minimal forbidden face. For complete interactions up to
order k on more than k binary sites this gives exactly 2^k replicas.
All energies, including degenerate ones, are tested by the same rule.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V] {K : Finset (Finset V)}
  {s u : Finset V} {m : ℕ}

/-- An absent face all of whose proper subfaces occur. -/
def Forbidden (K : Finset (Finset V)) (s : Finset V) : Prop :=
  s ∉ K ∧ ∀ t, t ⊂ s → t ∈ K

theorem forbidden_below (n : s ∉ K) : ∃ u ⊆ s, Forbidden K u := by
  let D := s.powerset.filter fun t => t ∉ K
  have a : s ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), n⟩
  obtain ⟨u,h,least⟩ := exists_min_image D card ⟨s,a⟩
  obtain ⟨b,c⟩ := mem_filter.mp h
  have sub := mem_powerset.mp b
  refine ⟨u,sub,c,fun t lt => ?_⟩
  exact by_contra fun k => (card_lt_card lt).not_ge
    (least _ (mem_filter.mpr ⟨mem_powerset.mpr (lt.1.trans sub),k⟩))

variable [Fintype V]

/-- Every translate of a forbidden face annihilates the whole model. -/
theorem forbidden_silent (hK : Hereditary K) (n : u ∉ K) (b : Finset V) :
    Silent K (translated u b) := by
  intro t ht
  rw [translated_tally,if_neg]
  exact fun e => n (e ▸ hK ht (Finset.sdiff_subset : t \ b ⊆ t))

/-- The cost of revealing a new term is determined by the smallest
nonempty missing subface, even if the new term is much larger. -/
theorem exposes_iff_visible (hK : Hereditary K) (m : ℕ) (s : Finset V) :
    Exposes K m s ↔ ∃ u ⊆ s, u ∉ K ∧ Visible m u := by
  constructor
  · rintro ⟨z,r,a,n⟩
    obtain ⟨u,b,p,q,j⟩ := small_difference (spectralCharacterBalanced_of_replicaRealizes r) n
    exact ⟨u,b,fun t => q (a u t),p,j.trans (spectralCharacterPositiveMass_le_of_replicaRealizes r)⟩
  rintro ⟨u,b,n,v⟩
  refine ⟨translated u (s \ u),translated_realizes v _,forbidden_silent hK n _,?_⟩
  rw [translated_tally,Finset.sdiff_sdiff_eq_self b,if_pos rfl]
  exact pow_ne_zero _ (by norm_num)

/-- **Exact decision threshold.** No independence condition on the
unknown Hamiltonian is required. If the empty face is missing, global
energy shifts prevent a decision at every order. -/
theorem hereditary_decision (hK : Hereditary K) (m : ℕ) :
    Decides K m ↔ ∀ s, Forbidden K s → Visible m s := by
  rw [decides_iff]
  constructor
  · intro h s n
    obtain ⟨u,a,b,c⟩ := (exposes_iff_visible hK m s).mp (h s n.1)
    have sub : s ⊆ u := by_contra fun r => b (n.2 u ⟨a,r⟩)
    rwa [Subset.antisymm sub a]
  intro h s n
  obtain ⟨u,a,b⟩ := forbidden_below n
  exact (exposes_iff_visible hK _ _).mpr ⟨u,a,b.1,h u b⟩

/-- A concrete decision procedure. Only the minimal forbidden faces,
tested in all backgrounds, are needed. -/
theorem fits_by_translates (hK : Hereditary K) (order : Decides K m) (E : Finset V → ℝ) :
    Fits K E ↔ ∀ s, Forbidden K s → ∀ b, ResolvedReplicaDetects E m (translated s b) := by
  have fits := (hereditary_decision hK m).mp order
  constructor
  · intro h s n b
    exact ⟨translated_realizes (fits s n) b, silent_detuning (forbidden_silent hK n.1 _) h⟩
  intro h
  apply (fits_iff _ _).mpr
  intro s n
  obtain ⟨u,a,p⟩ := forbidden_below n
  rw [origin_detuning]
  exact difference_above a (fun b => (translated_detects E (fits u p) b).mp (h u p b)) _

theorem forbidden_through (k : ℕ) (s : Finset V) :
    Forbidden (through V k) s ↔ s.card = k + 1 := by
  constructor
  · rintro ⟨n,a⟩
    have l : k < s.card := lt_of_not_ge fun p => n (mem_through.mpr p)
    obtain ⟨i,t⟩ := card_pos.mp (by omega : 0 < s.card)
    have h := mem_through.mp (a _ (erase_ssubset t))
    rw [card_erase_of_mem t] at h
    omega
  intro e
  refine ⟨fun p => ?_,fun t l => mem_through.mpr ?_⟩
  · have a := mem_through.mp p
    omega
  have u := card_lt_card l
  omega

/-- **Replica complexity of diagonal k-locality.** Below 2^k there
are indistinguishable tables on opposite sides. At and above 2^k
the same test decides every real energy table. -/
theorem locality_iff {k : ℕ} (hk : k < Fintype.card V) (m : ℕ) :
    Decides (through V k) m ↔ 2 ^ k ≤ m := by
  rw [hereditary_decision (hereditary_through _ _)]
  constructor
  · intro h
    have b : k + 1 ≤ (univ : Finset V).card := by rwa [card_univ]
    obtain ⟨s,a⟩ := powersetCard_nonempty.mpr b
    have e := (mem_powersetCard.mp a).2
    simpa only [e,Nat.add_sub_cancel] using (h s ((forbidden_through k s).mpr e)).2
  intro h s n
  have e := (forbidden_through k s).mp n
  exact ⟨card_pos.mp (by omega),by simpa only [e,Nat.add_sub_cancel] using h⟩

/-- Actual test at the sharp order, with no restriction on degeneracy. -/
theorem locality_test {k : ℕ} (hk : k < Fintype.card V) (E : Finset V → ℝ) :
    Fits (through V k) E ↔
      ∀ s : Finset V, s.card = k + 1 → ∀ b,
        ResolvedReplicaDetects E (2 ^ k) (translated s b) := by
  rw [fits_by_translates (hereditary_through _ _) ((locality_iff hk _).mpr le_rfl)]
  simp only [forbidden_through]

#print axioms exposes_iff_visible
#print axioms hereditary_decision
#print axioms fits_by_translates
#print axioms locality_iff
#print axioms locality_test

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
