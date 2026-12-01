import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Triple
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Budget
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.CommonMask

/-! # An ordered family of missing transfers at bounded incidence -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
noncomputable section
variable {J V : Type*} [Fintype J] [Fintype V] [Nonempty V] [DecidableEq V]

/-- Choose one source order for all packets. Removing marked packets
costs two per nonmerger. Removing receivers of degree above B costs
at most two incidences per gate. The remaining loss is independent
of the length and feedback count of the gate word. -/
theorem weighted_packets (w : List (V×V)) (S : J → Finset V)
    (hs : ∀ i, 2<(S i).card) (hd : ∀ i j, i≠j → Disjoint (S i) (S j)) (B : ℕ) :
    ∃ (A : Finset J) (x y : A → V) (f : V → ℕ),
      (∀ i : A, x i∈S i ∧ y i∈S i ∧ ∀ z∈inputs w (y i), f z<f (x i)) ∧
      B*Fintype.card J≤B*(2*redundant w)+2*w.length+(B*2^(B+1))*A.card := by
  classical
  let F := univ.filter fun i => Disjoint (S i) (marked w)
  have hcount := unmarked_count w S hd
  change Fintype.card J≤2*redundant w+F.card at hcount
  have pick (i : J) : ∃ x y : V, i∈F → x∈S i ∧ y∈S i ∧ Forces w.length (degree w y+1)
      (fun b => ∀ z∈inputs w y, sourceRank w b z<sourceRank w b x) := by
    by_cases h : i∈F
    · obtain ⟨x,hx,y,hy,hp⟩ := packet_certificate w (S i) (hs i)
        (fun j hj => disjoint_left.mp (mem_filter.mp h).2 hj)
      exact ⟨x,y,fun _ => ⟨hx,hy,hp⟩⟩
    · exact ⟨Classical.choice inferInstance,Classical.choice inferInstance,fun hj => (h hj).elim⟩
  choose x y hp using pick
  have hy : Set.InjOn y F := by
    intro i hi j hj he
    by_contra hn
    exact disjoint_left.mp (hd i j hn) (hp i hi).2.1 (he.symm ▸ (hp j hj).2.1)
  let G := F.filter fun i => degree w (y i)≤B
  let P (i : J) (b : ℕ→Bool) := ∀ z∈inputs w (y i), sourceRank w b z<sourceRank w b (x i)
  have hG : ∀ i∈G, Forces w.length (B+1) (P i) := by
    intro i hi
    obtain ⟨hf,hdeg⟩ := mem_filter.mp hi
    obtain ⟨T,hT,a,hcard,hforce⟩ := (hp i hf).2.2
    exact ⟨T,hT,a,hcard.trans (Nat.add_le_add_right hdeg _),hforce⟩
  obtain ⟨b,A,hA,hP,hsize⟩ := common_certificate_mask G P hG
  have hsub : A⊆F := hA.trans (filter_subset ..)
  refine ⟨A,fun i => x i,fun i => y i,sourceRank w b,
    fun i => ⟨(hp i (hsub i.2)).1,(hp i (hsub i.2)).2.1,hP i i.2⟩,?_⟩
  have hlow := low_degree_count w F y hy B
  change B*F.card≤2*w.length+B*G.card at hlow
  calc
    _ ≤ B*(2*redundant w+F.card) := Nat.mul_le_mul_left _ hcount
    _ ≤ B*(2*redundant w)+(2*w.length+B*G.card) := by rw [Nat.mul_add]; exact Nat.add_le_add_left hlow _
    _ ≤ _ := by
      rw [←Nat.add_assoc,Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left B hsize) _

#print axioms weighted_packets
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
