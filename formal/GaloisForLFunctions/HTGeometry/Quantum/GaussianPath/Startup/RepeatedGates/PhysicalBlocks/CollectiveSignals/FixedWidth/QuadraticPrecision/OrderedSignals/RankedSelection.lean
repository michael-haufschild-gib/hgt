import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ForestOrder.Directed.Feedback
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.IndependentTests
import Mathlib.Data.Finset.Sort

/-! # A circuit-word subsequence of ordered absent transfers -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open Temporal Temporal.Feedback Temporal.Feedback.ForestOrder
noncomputable section
variable {J V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] [Fintype J]

/-- Select the largest profile and forest color, then sort by its rank.
An earlier flip cannot reach a later output even when ranks tie. -/
theorem ranked_missing_list (w : List (V×V)) (x y : J → V) (hm : ∀ i, x i∉inputs w (y i)) :
    ∃ L : List J, L.Nodup ∧ L.Pairwise (fun i j => x j∉inputs w (y i)) ∧
      Fintype.card J≤(1+2*redundant w)*(4*L.length) := by
  classical
  obtain ⟨color,z,hz⟩ := feedback_ordered_classes w x y hm
  let P (i : J) := (profile w (y i),color i)
  let D := (univ.image (profile w)) ×ˢ (univ : Finset (Bool×Bool))
  let F (p : Finset ℕ × (Bool×Bool)) := univ.filter fun i => P i=p
  obtain ⟨p,_,hmax⟩ := exists_max_image D (fun q => (F q).card) (univ_nonempty.image _ |>.product univ_nonempty)
  have hcov : (univ : Finset J)⊆D.biUnion F := fun i _ => mem_biUnion.mpr ⟨P i,
    mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hnum : D.card≤(1+2*redundant w)*4 := by
    simpa [D,Fintype.card_prod] using Nat.mul_le_mul_right 4 (number_of_profiles w)
  let le (i j : J) := decide (z i≤z j)
  let L := (F p).toList.mergeSort le
  have hperm : L.Perm (F p).toList := List.mergeSort_perm .. 
  have hnd := hperm.nodup_iff.mpr (F p).nodup_toList
  have hs : L.Pairwise fun i j => z i≤z j := by
    simpa only [L,le,decide_eq_true_eq] using List.pairwise_mergeSort (le:=le)
      (fun i j k hij hjk => by simpa only [le,decide_eq_true_eq] using le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
      (fun i j => by simpa only [le,Bool.or_eq_true,decide_eq_true_eq] using le_total (z i) (z j)) (F p).toList
  have hmem (i) (hi : i∈L) : P i=p := (mem_filter.mp (mem_toList.mp (hperm.mem_iff.mp hi))).2
  refine ⟨L,hnd,hs.imp_of_mem (fun {i j} hi hj hij hc => ?_),?_⟩
  · have he := (hmem j hj).trans (hmem i hi).symm
    exact hij.not_gt (hz j i (congrArg Prod.snd he) (congrArg Prod.fst he) hc)
  · have hn : L.length=(F p).card := hperm.length_eq.trans (F p).length_toList
    rw [hn,←card_univ]
    calc
      _ ≤ ∑ q∈D, (F q).card := (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _q∈D, (F p).card := sum_le_sum fun q hq => hmax q hq
      _ = D.card*(F p).card := by simp
      _ ≤ _ := (Nat.mul_le_mul_right _ hnum).trans_eq (Nat.mul_assoc ..)

#print axioms ranked_missing_list
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
