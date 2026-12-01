import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.UnsignedList
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.CalibratedPair

/-! # Calibrated physical signals on an ordered list of guarded triples -/

open Matrix Finset Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open OrderedSignals Temporal
noncomputable section

/-- A disjoint ordered family of guarded missing pairs fits within
two half-turns, independently of the other gates in the circuit. -/
theorem guarded_list_length {n : ℕ} {J : Type*} (e f : J → Fin (n+1))
    (ha : ∀ i, (e i).succ=(f i).castSucc) (u : PathShell n) (t : ℝ) (ht : t∈Ioc (0:ℝ) (1/1024))
    (C : TwoQubitCircuit (n+2)) (z : ℂ) (hz : ‖z‖=1)
    (hf : ‖unitaryEvolution (pathHamiltonian u) t-z • C.eval.val‖≤1/4) :
    let S i := tripleSites (e i) (f i)
    let N i := incidentSites (S i)
    (∀ i j, i≠j → Disjoint (N i) (N j)) →
    (∀ i, let d := ‖pathHamiltonian (packetPerturbation (e i) (f i) u)‖
          let E := ∑ l∈(N i).biUnion pathIncidentLabels, |u l|
          4*d*(2*E+d)≤1/256) →
    ∀ (x y : J → Fin (n+2)), (∀ i, x i∈S i ∧ y i∈S i ∧ x i∉inputs (circuitWord C) (y i)) →
    ∀ L : List J, L.Nodup → L.Pairwise (fun i j => x j∉inputs (circuitWord C) (y i)) →
      (L.length:ℝ)*t^2<40*π := by
  classical
  intro S N hd hcal x y hm L hnd hcross
  let U : unitary (Register (n+2)) := ⟨_,unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t⟩
  have data (i : J) := calibrated_wire_pair (ha i) (hm i).1 (hm i).2.1
    (show x i≠y i from fun h => (hm i).2.2 (h ▸ knows_self _ _)) u
    (show t∈Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.trans (by norm_num)⟩) (hcal i)
  choose w a θ hw₁ hw₂ haS hflip hlo hhi hroot herr using data
  have hdL : L.Pairwise (fun i j => Disjoint (a i).sites (a j).sites) := by
    apply hnd.imp
    intro i j h
    rw [haS,haS]
    exact hd i j h
  have hs (i : J) : S i⊆N i := subset_union_left
  have hp : L.Pairwise (fun i j => (w j).output∉inputs (circuitWord C) (w i).input ∧ (w i).input≠(w j).input) := by
    apply (hcross.and hnd).imp
    intro i j h
    rw [hw₁,hw₂,hw₂]
    refine ⟨h.1,fun he => Finset.disjoint_left.mp (hd i j h.2) (hs i (hm i).2.1) ?_⟩
    rw [he]
    exact hs j (hm j).2.1
  exact unsigned_ordered_angles U C z hz hf L w a hdL (fun i _ => hflip i)
    (fun i _ => by rw [hw₁,hw₂]; exact (hm i).2.2) hp ht θ
    (fun i _ => ⟨hlo i,hhi i,hroot i⟩) (fun i _ => herr i)

#print axioms guarded_list_length
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
