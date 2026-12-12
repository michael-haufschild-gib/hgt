import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.SpinCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Prefix
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.CoordinateSlope
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Slicing.SortedRows

/-! # The onsite derivatives of a simple isospectral family -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
open Majorana
noncomputable section
variable {K : ℕ} {d w : Fin K → ℝ}

abbrev levels (K : ℕ) := sortedEnsembleSpectrum (chainPauliFin_isHermitian K)

theorem numbered_sector (hd : ∀ i, 0 < d i) (hi : Function.Injective fun i => d i ^ 2)
    (hw : ∀ i, 0 < w i) (x : Fin K → Bool) :
    ∃ E : Op (Fin (2^K)), trace E ≠ 0 ∧
      spectralEnsembleMatrix (chainPauliFin K) (physical d w) * E = level d x • E ∧
      E * spectralEnsembleMatrix (chainPauliFin K) (physical d w) = level d x • E ∧
      ∀ i : Fin K, trace (E * chainPauliFin K (onsiteZ i)) =
        compression (r:=i.val+1) i.isLt d w x • trace E := by
  obtain ⟨E,ht,hl,hr,hz⟩ :=
    quadratic_packet (left_family K) (right_family K) (left_right K) hd hi hw x
  rw [physical_matrix hd hi hw]
  refine ⟨number E,?_,?_,?_,?_⟩
  · rw [number,trace_reindex_qubitConfigFin,ht]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  · rw [number,number,reindex_qubitConfigFin_mul,hl]
    rfl
  · rw [number,number,reindex_qubitConfigFin_mul,hr]
    rfl
  · intro i
    have h := hz (i.val+1) i.isLt
    rw [paired_prefix] at h
    rw [generator_onsite,number,number,reindex_qubitConfigFin_mul,
      trace_reindex_qubitConfigFin,trace_reindex_qubitConfigFin]
    exact h

/-- The rank of a sign sector does not change with the masses. -/
def label (d : Fin K → ℝ) : (Fin K → Bool) ≃ Fin (2^K) :=
  (qubitConfigFin K).trans (Tuple.sort (level d ∘ (qubitConfigFin K).symm)).symm

theorem simple_family (hd : ∀ i, 0 < d i) (hi : Function.Injective fun i => d i ^ 2)
    (he : Function.Injective (level d)) (hw : ∀ i, 0 < w i) :
    physical d w ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K) ∧
    ∀ x, levels K (physical d w) (label d x) = level d x := by
  let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) (physical d w)
  let q := qubitConfigFin K
  let l := level d ∘ q.symm
  have hex (j : Fin (2^K)) : ∃ i, hH.eigenvalues i = l j := by
    obtain ⟨E,ht,hl,_⟩ := numbered_sector hd hi hw (q.symm j)
    exact sector_energy hH ht hl
  choose s hs using hex
  have hj : Function.Injective l := he.comp q.symm.injective
  have hb : Function.Bijective s := Function.Injective.bijective_of_finite (by
    intro i j hij
    apply hj
    rw [←hs,←hs,hij])
  have hm : sortedTuple hH.eigenvalues = sortedTuple l := by
    refine eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) (monotone_sortedTuple _) ?_
    intro p
    rw [sum_pow_sortedTuple,sum_pow_sortedTuple]
    rw [←Equiv.sum_comp (Equiv.ofBijective s hb) (fun i => hH.eigenvalues i ^ p)]
    exact sum_congr rfl fun i _ => congrArg (fun z => z^p) (hs i)
  constructor
  · intro a b
    obtain ⟨i,rfl⟩ := hb.2 a
    obtain ⟨j,rfl⟩ := hb.2 b
    rw [hs,hs]
    exact fun h => congrArg s (hj h)
  · intro x
    change sortedTuple hH.eigenvalues ((Tuple.sort l).symm (q x)) = _
    rw [hm,sortedTuple_symm_apply]
    exact congrArg (level d) (q.symm_apply_apply x)

/-- All leading compression minors occur as single derivatives in the
original numbered onsite fields, in the same order at every positive mass. -/
theorem sorted_slope (hd : ∀ i, 0 < d i) (hi : Function.Injective fun i => d i ^ 2)
    (he : Function.Injective (level d)) (hw : ∀ i, 0 < w i) (x : Fin K → Bool) (i : Fin K) :
    realMixed [onsiteZ i] (fun θ => levels K θ (label d x)) (physical d w) =
      compression (r:=i.val+1) i.isLt d w x := by
  obtain ⟨E,ht,hl,hr,hz⟩ := numbered_sector hd hi hw x
  obtain ⟨hs,ho⟩ := simple_family hd hi he hw
  rw [←ho x] at hl hr
  have ha := coordinate_slope (chainPauliFin_isHermitian K) _ hs (label d x) (onsiteZ i) E hl hr
  rw [hz,Complex.real_smul] at ha
  exact Complex.ofReal_injective (mul_right_cancel₀ ht ha.symm)

#print axioms sorted_slope
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
