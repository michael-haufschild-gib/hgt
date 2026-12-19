import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CalibratedGraph
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ModelMembership

/-!
# Exact support on the periodic circuit examples

All calibrated energies are commensurate. The contrasts still read
individual edge coefficients, and the resolved tests of order two
therefore recover the full graph on the labelled register.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset

variable {n N p : ℕ} {I : Type*} [Fintype I]

/-- Express the Boolean register by its occupied sites. -/
def cube (E : (Fin n → Bool) → ℝ) (s : Finset (Fin n)) :=
  E (fun i => decide (i ∈ s))

theorem edge_contrast (A : I → Finset (Fin n)) (c : I → ℝ) (s : Finset (Fin n)) :
    finiteTorusCharacterDetuning (contrast s) (cube (pairEnergy A c)) =
      ∑ i, if s = A i then (-1:ℝ)^s.card * c i else 0 := by
  have d (x) : cube (pairEnergy A c) x = ∑ i, energy {A i} (fun _ => c i) x := by
    have e : active (fun j => decide (j ∈ x)) = x := by ext j; simp
    simp only [cube,pairEnergy,e,energy,sum_singleton]
  unfold finiteTorusCharacterDetuning
  simp_rw [d,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (contrast_detuning {A i} (fun _ => c i) s).trans (by simp only [mem_singleton])

theorem edge_absent {A : I → Finset (Fin n)} {c : I → ℝ}
    (inj : Function.Injective A) (nz : ∀ i, c i ≠ 0) (s : Finset (Fin n)) :
    finiteTorusCharacterDetuning (contrast s) (cube (pairEnergy A c)) = 0 ↔
      ∀ i, s ≠ A i := by
  rw [edge_contrast]
  constructor
  · intro h i e
    rw [sum_eq_single i,if_pos e] at h
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (nz i) h
    · exact fun j _ n => if_neg fun r => n (inj (r.symm.trans e))
    exact fun m => (m (mem_univ _)).elim
  intro r
  exact sum_eq_zero fun i _ => if_neg (r i)

/-- The exact class of monomial expansions for any positive table
on a simple hypergraph, including the calibrated graphs. -/
theorem pair_models {A : I → Finset (Fin n)} {c : I → ℝ}
    (inj : Function.Injective A) (nz : ∀ i, c i ≠ 0) (K : Finset (Finset (Fin n))) :
    Fits K (cube (pairEnergy A c)) ↔ ∀ i, A i ∈ K := by
  rw [fits_iff]
  simp only [edge_absent inj nz]
  exact ⟨fun h i => by_contra fun m => h _ m i rfl,
    fun h _ m i e => m (e.symm ▸ h i)⟩

theorem pair_record {A : I → Finset (Fin n)} {c : I → ℝ}
    (inj : Function.Injective A) (nz : ∀ i, c i ≠ 0) (s : Finset (Fin n))
    (d : s.card = 2) :
    ResolvedReplicaDetects (cube (pairEnergy A c)) 2 (contrast s) ↔ ∀ i, s ≠ A i := by
  have vis : Visible 2 s := ⟨card_pos.mp (by omega),by rw [d]; decide⟩
  rw [ResolvedReplicaDetects,and_iff_right (contrast_realizes vis),edge_absent inj nz]

/-- No restriction on arithmetic relations between the weights. -/
theorem calibrated_support (a : 2 ≤ N) (b : 2*N ≤ n) (v : Edge N → ZMod p) :
    (∀ K, Fits K (cube (calibrated a b v)) ↔ ∀ e, graph a b e ∈ K) ∧
    ∀ s : Finset (Fin n), s.card = 2 →
      (ResolvedReplicaDetects (cube (calibrated a b v)) 2 (contrast s) ↔ ∀ e, s ≠ graph a b e) := by
  have nz (e) : liftedWeight v e ≠ 0 := by
    have d := denominator_pos N
    cases e <;> simp only [liftedWeight] <;> positivity
  exact ⟨pair_models (graph_injective a b) nz,pair_record (graph_injective a b) nz⟩

#print axioms edge_contrast
#print axioms pair_models
#print axioms pair_record
#print axioms calibrated_support

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
