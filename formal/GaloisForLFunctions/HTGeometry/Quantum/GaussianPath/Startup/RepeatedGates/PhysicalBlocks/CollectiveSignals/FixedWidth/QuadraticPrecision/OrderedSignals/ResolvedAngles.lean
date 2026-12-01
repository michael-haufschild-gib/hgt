import Mathlib.Analysis.Real.Pi.Bounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.PhysicalGap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.PhaseAngles
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.HalfTurnSelection

/-! # A bound on the number of missing transfers with a common phase direction -/

open Real Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open Temporal
noncomputable section
variable {N : ℕ} {J : Type*}

private theorem charge_sum (L : List J) (f : J → ℝ) {c : ℝ} (h : ∀ j∈L, f j≤c) :
    (L.map f).sum≤(L.length:ℝ)*c := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,add_mul,one_mul]
    linarith only [h j List.mem_cons_self,hh]

private theorem scalar_sum (L : List J) (f : J → ℝ) (v : ℝ) :
    (L.map (fun j => v*f j)).sum=v*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

/-- An ordered quarter-error fit cannot accumulate a half turn of
same-direction fourth-root angles. Each local replacement pays t²/128
and each measured fourth root contributes at least t²/20. -/
theorem resolved_ordered_angles (U : unitary (Register N)) (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1)
    (hfit : ‖U.val-z • C.eval.val‖≤1/4) (L : List J) (w : J → WireTest N) (a : J → LocalReading N)
    (hd : L.Pairwise fun i j => Disjoint (a i).sites (a j).sites)
    (hflip : ∀ i∈L, (a i).inFlip=(w i).flip)
    (hm : ∀ i∈L, (w i).output∉inputs (circuitWord C) (w i).input)
    (hp : L.Pairwise fun i j => (w j).output∉inputs (circuitWord C) (w i).input ∧ (w i).input≠(w j).input)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/1024)) (f : J → ℝ) (v : ℝ) (hv : v=1 ∨ v= -1)
    (hangle : ∀ i∈L, t^2/20≤f i ∧ f i≤2*t ∧ (a i).root=rootPhase (v*f i))
    (herr : ∀ i∈L, ‖star U.val*(w i).probe.val*U.val-(a i).outProbe.val‖≤t^2/128) :
    (L.length:ℝ)*t^2<20*π := by
  have hpos : 0≤t^2/20 := by positivity
  have hnon (i) (hi : i∈L) := hpos.trans (hangle i hi).1
  have hs : (L.length:ℝ)*(t^2/20)≤(L.map f).sum := length_angle L f (fun i hi => (hangle i hi).1)
  by_contra! hn
  have hu : π≤(L.map f).sum := by linarith only [hn,hs]
  obtain ⟨P,hP,hlo,hhi⟩ := prefix_angle L f (mul_nonneg zero_le_two ht.1.le)
    (fun i hi => ⟨hnon i hi,(hangle i hi).2.1⟩) pi_pos.le hu
  let A := P.map (fun i => v*f i)
  have hvabs : |v|=1 := hv.elim (fun h => by rw [h,abs_one]) (fun h => by rw [h,abs_neg,abs_one])
  have hA : A.sum=v*(P.map f).sum := scalar_sum P f v
  have habs : A.map abs=P.map f := by
    rw [show A=P.map (fun i => v*f i) from rfl,List.map_map]
    exact List.map_congr_left (fun i hi => by
      simp only [Function.comp_apply,abs_mul,hvabs,one_mul,abs_of_nonneg (hnon i (hP.subset hi))])
  have hnear : |A.sum-π|≤2*t ∨ |A.sum-(-π)|≤2*t := by
    rcases hv with hh|hh
    · left
      rw [hA,hh,one_mul,abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hhi]
    · right
      rw [hA,hh,neg_one_mul,neg_sub_neg,abs_of_nonpos (sub_nonpos.mpr hlo),neg_sub]
      linarith only [hhi]
  have hsep := half_turn_separation A (2*t) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [abs_mul,hvabs,one_mul,abs_of_nonneg (hnon i (hP.subset hi))]
    exact (hangle i (hP.subset hi)).2.1) hnear
  have hmap : A.map rootPhase=P.map (fun i => (a i).root) := by
    rw [show A=P.map (fun i => v*f i) from rfl,List.map_map]
    exact List.map_congr_left (fun i hi => (hangle i (hP.subset hi)).2.2.symm)
  dsimp only at hsep
  rw [habs,hmap] at hsep
  have hbound := physical_phase_gap U C z hz P w a (hd.sublist hP.sublist)
    (fun i hi => hflip i (hP.subset hi)) (fun i hi => hm i (hP.subset hi)) (hp.sublist hP.sublist)
  have he := charge_sum P _ (fun i hi => herr i (hP.subset hi))
  have hnum := length_angle P f (fun i hi => (hangle i (hP.subset hi)).1)
  have ht' := ht.2
  have hπ := Real.pi_lt_d2
  have hroot : 1/Real.sqrt 3≤3/5 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    have h : (5/3:ℝ)≤Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [h]
  have hD : 2*t≤1/512 := by linarith only [ht']
  have hv' : (7/2)*(2*t)*(P.map f).sum≤(7/2)*(1/512)*(3.15+1/512) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num))
      (hhi.trans (add_le_add hπ.le hD)) (pi_pos.le.trans hlo) (by norm_num)
  dsimp only at hbound
  linarith only [hsep,hbound,he,hnum,hhi,hD,hπ,hroot,hfit,hv']

#print axioms resolved_ordered_angles
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
