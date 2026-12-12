import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.CommonMask
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Triple

/-! # A second connectivity count in a chronological circuit

Retain only calls within an already connected component. For any
component of this second graph, order the merging calls so every
incoming source precedes a wire of that component. Bits need only
be specified on its boundary. One order then works on many components
at once. Their highest wires cannot receive from later sources. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
open RepeatedGates.Temporal RepeatedGates.Temporal.Feedback
open RepeatedGates.Temporal.Feedback.ComponentOrder
noncomputable section

variable {N : ℕ}
open private extend fix_bit from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Certificates

abbrev Calls (N : ℕ) := List (Fin N × Fin N)

/-- Calls inside an existing component, with their original endpoints. -/
def internal : Calls N → Calls N
  | [] => []
  | e::w => if Nonmerging e w then e::internal w else internal w

theorem internal_length (w : Calls N) : (internal w).length = redundant w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    by_cases h : Nonmerging e w <;> simp [internal,redundant,h,ih]

theorem components (w : Calls N) : N ≤ redundant w + (parts (internal w)).card := by
  have h := repeat_budget (internal w)
  rw [internal_length,Fintype.card_fin] at h
  omega

private theorem inherit_label {v : Calls N} {i j : Fin N}
    (e : Fin N × Fin N) (h : label v i=label v j) :
    label (e::v) i=label (e::v) j := by simp only [label,h]

private theorem past {e : Fin N × Fin N} {w : Calls N} {p : Fin N → Fin N}
    (h : ∀ i j, label (internal (e::w)) i=label (internal (e::w)) j → p i=p j) :
    (∀ i j, label (internal w) i=label (internal w) j → p i=p j) ∧
      (Nonmerging e w → p e.1=p e.2) := by
  by_cases he : Nonmerging e w
  · rw [internal,if_pos he] at h
    exact ⟨fun i j hij => h i j (inherit_label e hij),fun _ => h _ _ (by simp [label])⟩
  rw [internal,if_neg he] at h
  exact ⟨h,fun h' => (he h').elim⟩

def contacts (p : Fin N → Fin N) (a : Fin N) : Calls N → ℕ
  | [] => 0
  | e::w => contacts p a w + if p e.1=a ∨ p e.2=a then 1 else 0

private theorem total (w : Calls N) (p : Fin N → Fin N) (s : Finset (Fin N)) :
    ∑ i ∈ s, contacts p i w ≤ 2*w.length := by
  induction w with
  | nil => simp [contacts]
  | cons e w ih =>
    have h : (s.filter fun i => p e.1=i ∨ p e.2=i).card ≤ 2 := by
      have hs : (s.filter fun i => p e.1=i ∨ p e.2=i) ⊆ {p e.1,p e.2} := by
        intro i hi
        rcases (mem_filter.mp hi).2 with rfl|rfl <;> simp
      exact (card_le_card hs).trans ((card_insert_le ..).trans (by rw [card_singleton]))
    simp only [contacts,sum_add_distrib,←card_filter,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add ih h

def protectedAt (w : Calls N) (p : Fin N → Fin N) (a : Fin N) (b : ℕ → Bool) :=
  ∀ y, p y=a → ∀ z ∈ inputs w y, ∃ x, p x=a ∧ label w z=label w x ∧
    (z=x ∨ rank b w z<rank b w x)

private theorem retain {w : Calls N} {p : Fin N → Fin N} {a y z : Fin N} {b : ℕ → Bool}
    (e : Fin N × Fin N) (h : protectedAt w p a b) (hy : p y=a) (hz : z ∈ inputs w y) :
    ∃ x, p x=a ∧ label (e::w) z=label (e::w) x ∧
      (z=x ∨ rank b (e::w) z<rank b (e::w) x) := by
  obtain ⟨x,hx,hl,h'⟩ := h _ hy _ hz
  exact ⟨x,hx,inherit_label e hl,h'.imp_right (lift_order b e w hl)⟩

private theorem protect (w : Calls N) (p : Fin N → Fin N) (a : Fin N)
    (hp : ∀ i j, label (internal w) i=label (internal w) j → p i=p j) :
    Forces w.length (contacts p a w) (protectedAt w p a) := by
  induction w with
  | nil =>
    refine ⟨∅,empty_subset _,fun _ => false,le_rfl,fun _ _ y hy z hz => ?_⟩
    obtain rfl := mem_singleton.mp hz
    exact ⟨_,hy,rfl,Or.inl rfl⟩
  | cons e w ih =>
    obtain ⟨h₀,h₁⟩ := past hp
    rw [contacts,List.length_cons]
    by_cases ht : p e.1=a ∨ p e.2=a
    · rw [if_pos ht]
      have hj : label (e::w) e.1=label (e::w) e.2 := by simp [label]
      by_cases hu : p e.1=a ∧ p e.2=a
      · apply fix_bit (ih h₀) false
        intro b hb _ y hy z hz
        rw [inputs] at hz
        split at hz
        · exact (mem_union.mp hz).elim (retain e hb hu.1) (retain e hb hu.2)
        exact retain e hb hy hz
      have hn : label w e.1≠label w e.2 := by
        intro he
        have h := h₁ he
        exact hu (ht.elim (fun h' => ⟨h',h.symm.trans h'⟩) (fun h' => ⟨h.trans h',h'⟩))
      rcases ht with h|h
      · obtain ⟨bit,hbit⟩ := choose_side e w _ _ hj hn
        apply fix_bit (ih h₀) bit
        intro b hb he y hy z hz
        rw [inputs] at hz
        split at hz
        · rcases mem_union.mp hz with hz|hz
          · exact retain e hb h hz
          have hl := label_of_input w hz
          exact ⟨_,h,(inherit_label e hl).trans hj.symm,Or.inr (hbit b he z hl)⟩
        exact retain e hb hy hz
      obtain ⟨bit,hbit⟩ := choose_side e w _ _ hj.symm hn.symm
      apply fix_bit (ih h₀) bit
      intro b hb he y hy z hz
      rw [inputs] at hz
      split at hz
      · rcases mem_union.mp hz with hz|hz
        · have hl := label_of_input w hz
          exact ⟨_,h,(inherit_label e hl).trans hj,Or.inr (hbit b he z hl)⟩
        exact retain e hb h hz
      exact retain e hb hy hz
    rw [if_neg ht,Nat.add_zero]
    apply extend (ih h₀)
    intro b hb y hy z hz
    have hn : ¬(y=e.1 ∨ y=e.2) := by
      rintro (rfl|rfl)
      · exact ht (Or.inl hy)
      · exact ht (Or.inr hy)
    rw [inputs,if_neg hn] at hz
    exact retain e hb hy hz

private def pos (w : Calls N) (b : ℕ → Bool) (i : Fin N) := rank b w i*N+i.val

private theorem score_lt (w : Calls N) (b : ℕ → Bool) {i j : Fin N}
    (h : rank b w i<rank b w j) : pos w b i<pos w b j := by
  have hh := Nat.mul_le_mul_right N h
  rw [Nat.succ_mul] at hh
  unfold pos
  omega

private theorem score_injective (w : Calls N) (b : ℕ → Bool) : Function.Injective (pos w b) := by
  intro i j he
  rcases lt_trichotomy (rank b w i) (rank b w j) with h|h|h
  · exact ((score_lt w b h).ne he).elim
  · unfold pos at he
    rw [h] at he
    exact Fin.ext (Nat.add_left_cancel he)
  exact ((score_lt w b h).ne he.symm).elim

/-- One receiver per certified component. Its entire cone lies
no higher than the receiver in the common total order. -/
theorem ranked (w : Calls N) (B : ℕ) :
    ∃ (f : Fin N → ℕ) (s : Finset (Fin N)), Function.Injective f ∧
      (∀ i ∈ s, ∀ j ∈ inputs w i, f j ≤ f i) ∧
      B*N ≤ B*redundant w + 2*w.length + B*2^B*s.card := by
  classical
  let p := label (internal w)
  let F := parts (internal w)
  let G := F.filter fun i => contacts p i w ≤ B
  have hcard : B*F.card ≤ 2*w.length + B*G.card := by
    have ht := total w p (F \ G)
    have hl (i) (hi : i ∈ F \ G) : B ≤ contacts p i w :=
      (lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))).le
    have hc : B*(F \ G).card ≤ 2*w.length := by
      simpa [Nat.mul_comm] using (sum_le_sum hl).trans ht
    rw [←card_sdiff_add_card_eq_card (show G ⊆ F from filter_subset ..),Nat.mul_add]
    exact Nat.add_le_add_right hc _
  have hcert (i) (hi : i ∈ G) : Forces w.length B (protectedAt w p i) := by
    obtain ⟨T,hT,a,hc,hh⟩ := protect w p i (fun _ _ h => h)
    exact ⟨T,hT,a,hc.trans (mem_filter.mp hi).2,hh⟩
  obtain ⟨b,A,hA,hb,hc⟩ := common_certificate_mask G _ hcert
  let f := pos w b
  have pick (i : A) : ∃ y, p y=i.val ∧ ∀ z ∈ inputs w y, f z ≤ f y := by
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp (hA i.property)).1
    let U := univ.filter fun j => p j=i.val
    obtain ⟨y,hy,hm⟩ := U.exists_max_image f ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have hy' := (mem_filter.mp hy).2
    refine ⟨y,hy',fun z hz => ?_⟩
    obtain ⟨k,hk,_,h⟩ := hb _ i.property _ hy' _ hz
    apply le_trans _ (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
    rcases h with rfl|h
    · exact le_rfl
    exact (score_lt w b h).le
  choose y hy hm using pick
  let s := univ.image y
  have hs : s.card=A.card := by
    have hin : Function.Injective y := fun i j h =>
      Subtype.ext ((hy i).symm.trans ((congrArg p h).trans (hy j)))
    unfold s
    rw [card_image_of_injective _ hin,card_univ,Fintype.card_coe]
  refine ⟨f,s,score_injective w b,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hm i
  have hu : N ≤ redundant w + F.card := components w
  have h := Nat.mul_le_mul_left B hu
  rw [Nat.mul_add] at h
  rw [hs,Nat.mul_assoc B (2^B)]
  exact h.trans ((Nat.add_le_add_left hcard _).trans (by
    rw [←Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left B hc) _))

#print axioms ranked

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers
