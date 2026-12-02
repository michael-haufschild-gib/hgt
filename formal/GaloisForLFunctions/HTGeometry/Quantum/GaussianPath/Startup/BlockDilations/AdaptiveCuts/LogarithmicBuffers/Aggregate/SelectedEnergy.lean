import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.Radii
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.SubsetMiss
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalDraw

/-! # Concentration of the total energy of the selected Gaussian seams -/

open Finset Set Real MeasureTheory
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
open private actual_bond from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalDraw
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
variable {n N : ℕ}

/-- A single weak member in each subset bounds the sum of the selected
energies. The exceptional probability pays only for subsets of buffers. -/
theorem selected_seam_energy_tail (hN : 0<N) {w : ℝ} (hw : 0≤w) :
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    let q := (n+1)/(3*N)
    w*sqrt (sqrt (q:ℝ))≤1 →
    pathPauliDisorderLaw.real {ω | let z := (pathPauliDisorderShell ω n).ofLp
      let p := owners (bondLabels (n:=n) hN) z
      18*q*w^2<energyOn (cutLabels (bufferedOwner hN p)) z} ≤
      (2:ℝ)^q*exp (-((q:ℝ)*N*(2*gaussianDensityFloor*w)^9)) := by
  classical
  intro q hmax
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let W := subsetRadius w q
  let B := (q:ℝ)*N*(2*gaussianDensityFloor*w)^9
  have hr (T : Finset (Fin q)) (hn : T.Nonempty) := subsetRadius_tail (N:=N)
    gaussianDensityFloor_pos.le hw (card_pos.mpr hn) ((card_le_univ T).trans_eq (Fintype.card_fin q)) hmax
  have hp := uniform_subset_miss_tail (N:=N) W B (fun T hn => (hr T hn).1) (fun T hn => (hr T hn).2)
  apply (measureReal_mono (μ:=pathPauliDisorderLaw) _ (measure_ne_top _ _)).trans hp
  intro ω hω
  by_contra hn
  let z := (pathPauliDisorderShell ω n).ofLp
  let L := bondLabels (n:=n) hN
  let p := owners L z
  let v (b : Fin q) := bondSquare (L b (p b)) z
  have hsub (T : Finset (Fin q)) (hT : T.Nonempty) : ∃ b∈T, v b≤9*(W T.card)^2 := by
    have hs : ¬∀ b∈T, ω∈misses N b.val (W T.card) := fun h =>
      hn (Set.mem_iUnion.mpr ⟨T,hT,h⟩)
    push Not at hs
    obtain ⟨b,hb,hmiss⟩ := hs
    change ¬∀ j : Fin N, (fun k => ω (candidateIndex (3*N*b.val) (j,k)))∉weakBond (W T.card) at hmiss
    push Not at hmiss
    obtain ⟨j,hj⟩ := hmiss
    refine ⟨b,hb,((ownerCell_iff L p z).mpr rfl b).1 j |>.trans ?_⟩
    have hcoord (k : Fin 9) : |z (L b j k)|≤W T.card := by
      change |pathPauliDisorderShell ω n (bondLabels hN b j k)|≤_
      rw [actual_bond (n:=n) ω hN b j k]
      exact abs_le.mpr (hj k (Set.mem_univ k))
    dsimp only [bondSquare]
    have h := sum_le_sum (s:=univ) fun (k : Fin 9) _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
  have hsum := subsetRadius_total (univ : Finset (Fin q)) v w fun T _ hT => by
    simpa only [card_univ,Fintype.card_fin,W] using hsub T hT
  simp only [card_univ,Fintype.card_fin] at hsum
  change 18*(q:ℝ)*w^2<energyOn (cutLabels (bufferedOwner (n:=n) hN p)) z at hω
  apply hω.not_ge
  change energyOn (cutLabels (bufferedOwner hN p)) z≤_
  rw [energyOn,bufferedOwner_cut]
  apply (Finset.sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)).trans
  simpa only [Fintype.sum_prod_type,v,bondSquare,L] using hsum

#print axioms selected_seam_energy_tail
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
