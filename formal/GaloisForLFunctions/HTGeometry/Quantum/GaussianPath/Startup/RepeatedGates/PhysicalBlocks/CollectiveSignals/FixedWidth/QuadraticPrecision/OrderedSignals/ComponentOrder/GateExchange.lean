import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.ComponentOrder.GuardedList
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Packets
import Mathlib.Data.Finset.Sort

/-! # Fixed-error exchange between nonmergers and receiver degree -/

open Matrix Finset Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open Temporal Feedback ComponentOrder
noncomputable section

private theorem sorted_family {J : Type*} [Fintype J] (f : J → ℕ) :
    ∃ L : List J, L.Nodup ∧ L.Pairwise (fun i j => f i≤f j) ∧ L.length=Fintype.card J := by
  classical
  let le (i j : J) := decide (f i≤f j)
  let A := (univ : Finset J)
  let L := A.toList.mergeSort le
  have hperm : L.Perm A.toList := List.mergeSort_perm ..
  refine ⟨L,hperm.nodup_iff.mpr A.nodup_toList,?_,hperm.length_eq.trans (A.length_toList.trans card_univ)⟩
  simpa only [L,le,decide_eq_true_eq] using List.pairwise_mergeSort (le:=le)
    (fun i j k hij hjk => by simpa only [le,decide_eq_true_eq] using le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
    (fun i j => by simpa only [le,Bool.or_eq_true,decide_eq_true_eq] using le_total (f i) (f j)) A.toList

/-- After paying the marked packets and the receivers above degree B,
all remaining missing transfers admit a single order with a loss at
most two to the power B+1. -/
theorem component_gate_exchange {n : ℕ} {J : Type*} [Fintype J] (e f : J → Fin (n+1))
    (ha : ∀ i, (e i).succ=(f i).castSucc) (u : PathShell n) (t : ℝ) (ht : t∈Ioc (0:ℝ) (1/1024))
    (C : TwoQubitCircuit (n+2)) (z : ℂ) (hz : ‖z‖=1)
    (hf : ‖unitaryEvolution (pathHamiltonian u) t-z • C.eval.val‖≤1/4) :
    let S i := tripleSites (e i) (f i)
    let N i := incidentSites (S i)
    (∀ i j, i≠j → Disjoint (N i) (N j)) →
    (∀ i, let d := ‖pathHamiltonian (packetPerturbation (e i) (f i) u)‖
          let E := ∑ l∈(N i).biUnion pathIncidentLabels, |u l|
          4*d*(2*E+d)≤1/256) →
    ∀ B : ℕ, ((B:ℝ)*((Fintype.card J:ℝ)-2*(redundant (circuitWord C):ℝ))-2*(C.gateCount:ℝ))*t^2
      ≤ (B:ℝ)*2^(B+1)*(40*π) := by
  classical
  intro S N hd hcal B
  have hs (i : J) : S i⊆N i := subset_union_left
  obtain ⟨A,x,y,r,hp,hcount⟩ := weighted_packets (circuitWord C) S
    (fun i => by rw [show (S i).card=3 from tripleSites_card (ha i)]; decide)
    (fun i j h => (hd i j h).mono (hs i) (hs j)) B
  obtain ⟨L,hnd,hord,hl⟩ := sorted_family (fun i : A => r (x i))
  have hmiss (i : A) : x i∉inputs (circuitWord C) (y i) := fun hh => (lt_irrefl _ ((hp i).2.2 _ hh))
  have hcross : L.Pairwise (fun i j => x j∉inputs (circuitWord C) (y i)) :=
    hord.imp (fun {i j} h hh => h.not_gt ((hp i).2.2 (x j) hh))
  have hlen := guarded_list_length (fun i : A => e i) (fun i : A => f i) (fun i => ha i) u t ht C z hz hf
    (fun i j hij => hd i j (fun he => hij (Subtype.ext he))) (fun i => hcal i) x y
    (fun i => ⟨(hp i).1,(hp i).2.1,hmiss i⟩) L hnd hcross
  rw [hl,Fintype.card_coe] at hlen
  rw [circuitWord_length] at hcount
  have hc := (Nat.cast_le (α:=ℝ)).mpr hcount
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hh := mul_le_mul_of_nonneg_left hlen.le (mul_nonneg (Nat.cast_nonneg B) (pow_nonneg (by norm_num : (0:ℝ)≤2) (B+1)))
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),hh]

#print axioms component_gate_exchange
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
