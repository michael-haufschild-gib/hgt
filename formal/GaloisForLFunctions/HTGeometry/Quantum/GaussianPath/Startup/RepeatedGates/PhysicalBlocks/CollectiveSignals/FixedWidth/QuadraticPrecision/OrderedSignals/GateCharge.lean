import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.RankedSelection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.UnsignedList
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.CalibratedPair
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.Packets.Unmarked

/-! # A quadratic price for redundant gates at fixed projective error -/

open Matrix Finset Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open OrderedSignals Temporal Feedback
noncomputable section

/-- Four ordered colors per feedback profile suffice to read every
unmarked triple. Each color admits at most O(t⁻²) missing transfers. -/
theorem ordered_gate_charge {n : ℕ} {J : Type*} [Fintype J] (e f : J → Fin (n+1))
    (ha : ∀ i, (e i).succ=(f i).castSucc) (u : PathShell n) (t : ℝ) (ht : t∈Ioc (0:ℝ) (1/1024))
    (C : TwoQubitCircuit (n+2)) (z : ℂ) (hz : ‖z‖=1)
    (hf : ‖unitaryEvolution (pathHamiltonian u) t-z • C.eval.val‖≤1/4) :
    let S i := tripleSites (e i) (f i)
    let N i := incidentSites (S i)
    (∀ i j, i≠j → Disjoint (N i) (N j)) →
    (∀ i, let d := ‖pathHamiltonian (packetPerturbation (e i) (f i) u)‖
          let E := ∑ l∈(N i).biUnion pathIncidentLabels, |u l|
          4*d*(2*E+d)≤1/256) →
      (Fintype.card J:ℝ)*t^2≤2000*((redundant (circuitWord C):ℝ)+1) := by
  classical
  intro S N hd hcal
  let U : unitary (Register (n+2)) := ⟨_,unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t⟩
  have hs (i : J) : S i⊆N i := subset_union_left
  obtain ⟨T,_,x,y,hmiss,hnum⟩ := unmarked_missing_pairs (circuitWord C) univ S
    (fun i _ => by rw [show (S i).card=3 from tripleSites_card (ha i)]; decide)
    (fun i _ j _ hij => (hd i j hij).mono (hs i) (hs j))
  have missing (i : T) := (hmiss i i.2).2.2
  obtain ⟨L,hnd,hcross,hcover⟩ := ranked_missing_list (circuitWord C)
    (fun i : T => x i) (fun i : T => y i) missing
  have data (i : T) := calibrated_wire_pair (ha i) (hmiss i i.2).1 (hmiss i i.2).2.1
    (show x i≠y i from fun h => missing i (h ▸ knows_self _ _)) u
    (show t∈Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.trans (by norm_num)⟩) (hcal i)
  choose w a θ hw₁ hw₂ haS hflip hlo hhi hroot herr using data
  have hdis {i j : T} (hn : i≠j) := hd i j (fun h => hn (Subtype.ext h))
  have hdL : L.Pairwise (fun i j => Disjoint (a i).sites (a j).sites) := by
    apply hnd.imp
    intro i j h
    rw [haS,haS]
    exact hdis h
  have hp : L.Pairwise (fun i j => (w j).output∉inputs (circuitWord C) (w i).input ∧ (w i).input≠(w j).input) := by
    apply (hcross.and hnd).imp
    intro i j h
    rw [hw₁,hw₂,hw₂]
    refine ⟨h.1,fun he => Finset.disjoint_left.mp (hdis h.2) (hs i (hmiss i i.2).2.1) ?_⟩
    rw [he]
    exact hs j (hmiss j j.2).2.1
  have hlen := unsigned_ordered_angles U C z hz hf L w a hdL (fun i _ => hflip i)
    (fun i _ => by rw [hw₁,hw₂]; exact missing i) hp ht θ
    (fun i _ => ⟨hlo i,hhi i,hroot i⟩) (fun i _ => herr i)
  rw [Fintype.card_coe] at hcover
  rw [Finset.card_univ] at hnum
  let r : ℝ := redundant (circuitWord C)
  have hn : (Fintype.card J:ℝ)≤2*r+(T.card:ℝ) := by dsimp only [r]; exact_mod_cast hnum
  have hc : (T.card:ℝ)≤(1+2*r)*(4*(L.length:ℝ)) := by dsimp only [r]; exact_mod_cast hcover
  have hr : 0≤r := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ ht.1.le (ht.2.trans (by norm_num : (1/1024:ℝ)≤1)) 2
  have hh := mul_le_mul_of_nonneg_left (hlen.trans_le (mul_le_mul_of_nonneg_left pi_lt_four.le (by norm_num))).le
    (show 0≤4*(1+2*r) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg t),mul_le_mul_of_nonneg_right hc (sq_nonneg t),
    mul_le_mul_of_nonneg_left hsq (show 0≤2*r by positivity),hh,hr]

#print axioms ordered_gate_charge
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
