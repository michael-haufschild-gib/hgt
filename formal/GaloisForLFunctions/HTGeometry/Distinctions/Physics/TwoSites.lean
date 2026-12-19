import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarResponse
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarInverse

/-!
# Arbitrarily late strict scalar differences on two additive binary sites

At parameters 1 and d, a dependence requires a signed first-site count of
magnitude at least d. This exact threshold persists for every positive
preparation. Even comparing only pairs of rationally dependent tables
cannot admit a finite bound in the number of sites or interaction order.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

/-- The two one-site terms. -/
def sites : Finset (Finset Bool) := {{false},{true}}

/-- The first site has coefficient 1, the second coefficient d. -/
def additivePair (d : ℕ) : Finset Bool → ℝ :=
  energy sites (fun t => if t = {true} then (d : ℝ) else 1)

private theorem additive_detuning (d : ℕ) (z : Finset Bool → ℤ) :
    finiteTorusCharacterDetuning z (additivePair d) = 0 ↔
      tally id z {false} + (d : ℤ) * tally id z {true} = 0 := by
  let c := fun t : Finset Bool => if t = {true} then (d : ℝ) else 1
  change finiteTorusCharacterDetuning z (energy sites c ∘ id) = 0 ↔ _
  rw [detuning_table,← Int.cast_eq_zero (α := ℝ)]
  simp [sites,c,Rat.smul_def,mul_comm]

private theorem count_bound {m : ℕ} {z : Finset Bool → ℤ}
    (r : SpectralCharacterReplicaRealizes m z) (s : Finset Bool) :
    (tally id z s).natAbs ≤ m := by
  obtain ⟨p,q,hp,hq,e⟩ := r
  let A := univ.filter (fun x : Finset Bool => s ⊆ x)
  have f : tally id z s = ((∑ x ∈ A, p x : ℕ) : ℤ) - ((∑ x ∈ A, q x : ℕ) : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    simp only [A,sum_filter,tally,id_eq,e]
  have b : ∑ x ∈ A, p x ≤ m := by
    rw [← hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have c : ∑ x ∈ A, q x ≤ m := by
    rw [← hq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [f]
  omega

variable {c : Finset Bool → ℝ} {m d : ℕ}

private theorem pair_sub (hc : LinearIndependent ℚ c) (d m : ℕ) (z : Finset Bool → ℤ)
    (h : ResolvedReplicaDetects (energy sites c) m z) :
    ResolvedReplicaDetects (additivePair d) m z := by
  have e := (resonance_iff id z sites hc).mp h.2
  refine ⟨h.1,(additive_detuning d z).mpr ?_⟩
  rw [e {false} (by simp [sites]),e {true} (by simp [sites]),mul_zero,add_zero]

private theorem pair_equal (hc : LinearIndependent ℚ c) (lt : m < d) :
    ResolvedReplicaDetects (energy sites c) m = ResolvedReplicaDetects (additivePair d) m := by
  funext z
  apply propext
  refine ⟨pair_sub hc d m z,fun a => ?_⟩
  have e := (additive_detuning _ _).mp a.2
  have b := count_bound a.1 {false}
  have zero : tally id z {true} = 0 := by
    by_contra n
    have p : 1 ≤ (tally id z {true}).natAbs := Int.natAbs_pos.mpr n
    have r := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left e)
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at r
    have q := Nat.mul_le_mul_left d p
    omega
  rw [zero,mul_zero,add_zero] at e
  refine ⟨a.1,(resonance_iff id z _ hc).mpr ?_⟩
  intro t h
  rcases mem_insert.mp h with rfl|u
  · exact e
  rwa [mem_singleton.mp u]

/-- One copy of the second site and d−1 empty rows versus d copies of
the first site. The three-label generator embeds unchanged. -/
private theorem pair_distinct (hc : LinearIndependent ℚ c) (p : 0 < d) (h : d ≤ m) :
    ResolvedReplicaDetects (energy sites c) m ≠ ResolvedReplicaDetects (additivePair d) m := by
  let f : Fin 3 → Finset Bool := ![∅,{true},{false}]
  let z := send f (delayedThreeLevelRelation d)
  have a : tally id z {false} = -(d : ℤ) := by
    unfold z
    rw [send_tally]
    simp [tally,Fin.sum_univ_three,f,delayedThreeLevelRelation]
  have b : tally id z {true} = 1 := by
    unfold z
    rw [send_tally]
    simp [tally,Fin.sum_univ_three,f,delayedThreeLevelRelation]
  have hit : ResolvedReplicaDetects (additivePair d) m z := by
    refine ⟨send_realizes f ((delayedThreeLevelRelation_detected_iff d m p).mpr h).1,
      (additive_detuning d _).mpr ?_⟩
    rw [a,b,mul_one,neg_add_cancel]
  intro eq
  rw [← eq] at hit
  exact one_ne_zero (b.symm.trans ((resonance_iff id z sites hc).mp hit.2 {true} (by simp [sites])))

theorem two_site_cutoff (hc : LinearIndependent ℚ c) (p : 0 < d)
    {w : Finset Bool → ℝ} (hw : ∀ x, 0 < w x) (m : ℕ) :
    (SameLimit (energy sites c) (additivePair d) w m ↔ m < d) ∧
    (fidelityReplicaCollisionMass w (energy sites c) m <
      fidelityReplicaCollisionMass w (additivePair d) m ↔ d ≤ m) := by
  have a := scalar_comparison hw (pair_sub hc d m)
  have r : ResolvedReplicaDetects (energy sites c) m =
      ResolvedReplicaDetects (additivePair d) m ↔ m < d :=
    ⟨fun eq => lt_of_not_ge fun u => pair_distinct hc p u eq,pair_equal hc⟩
  constructor
  · rw [same_limit_iff,a.2,r]
  rw [lt_iff_le_and_ne,and_iff_right a.1,Ne,a.2,r,not_lt]

/-- Two tables with the same two nonzero rational coefficients' positions
can first differ at an arbitrarily prescribed positive order. -/
theorem two_dependent (d : ℕ) (p : 0 < d)
    {w : Finset Bool → ℝ} (hw : ∀ x, 0 < w x) :
    (∀ m < d, SameLimit (additivePair d) (additivePair (d+1)) w m) ∧
      fidelityReplicaCollisionMass w (additivePair (d+1)) d <
        fidelityReplicaCollisionMass w (additivePair d) d := by
  obtain ⟨c,hc⟩ := exists_independent Bool
  have eq (m : ℕ) (h : m < d+1) :=
    (same_limit_iff _).mp ((two_site_cutoff hc (Nat.succ_pos d) hw m).1.mpr h)
  constructor
  · intro m n
    rw [same_limit_iff,← eq m (by omega)]
    exact ((same_limit_iff _).mp ((two_site_cutoff hc p hw m).1.mpr n)).symm
  rw [← eq d (by omega)]
  exact (two_site_cutoff hc p hw d).2.mpr le_rfl

#print axioms two_site_cutoff
#print axioms two_dependent

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
