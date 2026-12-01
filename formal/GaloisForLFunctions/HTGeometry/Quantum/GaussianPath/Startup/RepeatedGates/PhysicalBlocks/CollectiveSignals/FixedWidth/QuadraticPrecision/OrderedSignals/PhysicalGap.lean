import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.PhysicalTest
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.IndependentSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.Replacement

/-! # Operator-norm gap produced by disjoint missing physical signals -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open Temporal
open private pullback from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.OrderedReadings
noncomputable section
variable {N : ℕ} {J : Type*}

/-- Every local spectral choice satisfies the same upper bound if the
physical circuit has the ordered causal absences. Each replacement
is charged only at the two sampling probabilities. -/
theorem physical_phase_gap (U : unitary (Register N)) (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1)
    (L : List J) (w : J → WireTest N) (a : J → LocalReading N)
    (hd : L.Pairwise fun i j => Disjoint (a i).sites (a j).sites)
    (hflip : ∀ i∈L, (a i).inFlip=(w i).flip)
    (hm : ∀ i∈L, (w i).output∉inputs (circuitWord C) (w i).input)
    (hp : L.Pairwise fun i j => (w j).output∉inputs (circuitWord C) (w i).input ∧ (w i).input≠(w j).input) :
    let Z := L.map (fun j => (a j).root)
    let err := (L.map (fun j => ‖star U.val*(w j).probe.val*U.val-(a j).outProbe.val‖)).sum
    ‖(Z.map (phaseReading (1/2))).prod-(Z.map (phaseReading (1/4))).prod‖≤
      1/Real.sqrt 3+4*‖U.val-z • C.eval.val‖+(3/4)*err := by
  intro Z err
  let T := (L.map w).map WireTest.pair
  let B := (L.map a).map LocalReading.pair
  let M (p : ℝ) := star U.val*sandwichMean p T U.val
  let G (p : ℝ) := sandwichMean p B 1
  have hfit := missing_transfer_variation U C z hz (L.map w)
    (by intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj; exact hm i hi) (List.pairwise_map.mpr hp)
  change ‖M (1/2)-M (1/4)‖≤_ at hfit
  have hlocal := joint_phase_gap (L.map a) (List.pairwise_map.mpr hd)
  change ‖(((L.map a).map LocalReading.root).map (phaseReading (1/2))).prod-
    (((L.map a).map LocalReading.root).map (phaseReading (1/4))).prod‖≤‖G (1/2)-G (1/4)‖ at hlocal
  have he : (L.map a).map LocalReading.root=Z := List.map_map
  rw [he] at hlocal
  let data (i : J) := ((conjugated U (w i).pair).1,(a i).outProbe,(w i).flip)
  have change_reading (p : ℝ) (h : p∈Set.Icc (0:ℝ) 1) : ‖M p-G p‖≤p*err := by
    have hh := replace_probes p h (L.map data)
    dsimp only at hh
    simp only [List.map_map,Function.comp_def,data] at hh
    change ‖star U.val*sandwichMean p T U.val-sandwichMean p B 1‖≤_
    rw [pullback]
    have hb : B=L.map (fun j => ((a j).outProbe,(w j).flip)) := by
      rw [show B=(L.map a).map LocalReading.pair from rfl,List.map_map]
      exact List.map_congr_left (fun i hi => Prod.ext rfl (hflip i hi))
    rw [hb]
    have hv (i : J) : (U⁻¹*(w i).probe*U).val=star U.val*(w i).probe.val*U.val := rfl
    simpa only [T,List.map_map,Function.comp_def,err,conjugated,WireTest.pair,hv] using hh
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (G (1/2)) (M (1/2)) (G (1/4))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (M (1/2)) (M (1/4)) (G (1/4))
  rw [norm_sub_rev (G (1/2)) (M (1/2))] at h₁
  linarith only [hlocal,hfit,h₁,h₂,change_reading (1/2) (by norm_num),change_reading (1/4) (by norm_num)]

#print axioms physical_phase_gap
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
