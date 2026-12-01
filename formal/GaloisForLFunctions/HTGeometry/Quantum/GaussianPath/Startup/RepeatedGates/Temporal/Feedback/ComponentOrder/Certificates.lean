import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Ranks

/-! # Finite certificates for placing all inputs before a chosen source -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
variable {V : Type*} [DecidableEq V]

/-- A partial assignment of at most k of the first n bits forces P. -/
def Forces (n k : ℕ) (P : (ℕ→Bool) → Prop) : Prop :=
  ∃ F⊆range n, ∃ a : ℕ → Bool, F.card≤k ∧ ∀ b : ℕ → Bool, (∀ i∈F, b i=a i) → P b

private theorem extend {n k : ℕ} {P Q : (ℕ→Bool) → Prop} (h : Forces n k P)
    (f : ∀ b, P b → Q b) : Forces (n+1) k Q := by
  obtain ⟨F,hF,a,hk,hh⟩ := h
  exact ⟨F,hF.trans (range_mono (Nat.le_succ _)),a,hk,fun b hb => f b (hh b hb)⟩

private theorem fix_bit {n k : ℕ} {P Q : (ℕ→Bool) → Prop} (h : Forces n k P)
    (bit : Bool) (f : ∀ b, P b → b n=bit → Q b) : Forces (n+1) (k+1) Q := by
  classical
  obtain ⟨F,hF,a,hk,hh⟩ := h
  let a' (i : ℕ) := if i=n then bit else a i
  refine ⟨insert n F,insert_subset (mem_range.mpr (Nat.lt_succ_self _)) (hF.trans (range_mono (Nat.le_succ _))),
    a',(card_insert_le ..).trans (Nat.add_le_add_right hk 1),?_⟩
  intro b hb
  have hold (i) (hi : i∈F) : b i=a i := by
    simpa only [a',if_neg (mem_range.mp (hF hi)).ne] using hb i (mem_insert_of_mem hi)
  exact f b (hh b hold) (by simpa only [a',if_pos rfl] using hb n (mem_insert_self ..))

def below (w : List (V×V)) (x y : V) (b : ℕ→Bool) : Prop :=
  ∀ z∈inputs w y, rank b w z<rank b w x

def certified (w : List (V×V)) (x y : V) := Forces w.length (degree w y+1) (below w x y)

/-- A receiver that does not participate retains its old inputs and
their order relative to every wire in its old component. -/
theorem untouched_certificate (e : V×V) (w : List (V×V)) {x y : V}
    (hs : label w x=label w y) (ht : ¬touched e y) (h : certified w x y) : certified (e::w) x y := by
  change Forces (w.length+1) (degree (e::w) y+1) _
  rw [degree,if_neg ht,Nat.add_zero]
  apply extend h
  intro b hb z hz
  rw [inputs,if_neg (show ¬(y=e.1 ∨ y=e.2) from ht)] at hz
  exact lift_order b e w ((label_of_input w hz).trans hs.symm) (hb z hz)

private theorem same_after (e : V×V) (w : List (V×V)) {x y : V}
    (h : label w x=label w y) : label (e::w) x=label (e::w) y := by simp only [label,h]

/-- A participating unmarked receiver acquires an entire incoming
component for the price of one additional prescribed merger bit. -/
theorem touched_certificate (e : V×V) (w : List (V×V)) {x y : V}
    (hs : label w x=label w y) (ht : touched e y) (hn : ¬Nonmerging e w)
    (h : certified w x y) : certified (e::w) x y := by
  have hjoin : label (e::w) e.1=label (e::w) e.2 := by simp [label]
  have he : label w e.1≠label w e.2 := hn
  change Forces (w.length+1) (degree (e::w) y+1) _
  rw [degree,if_pos ht]
  rcases ht with rfl|rfl
  · obtain ⟨bit,hbit⟩ := choose_side e w x e.2 ((same_after e w hs).trans hjoin)
      (fun hh => he (hs.symm.trans hh))
    apply fix_bit h bit
    intro b hb hx z hz
    rcases Finset.mem_union.mp (show z∈inputs w e.1∪inputs w e.2 from by simpa [inputs] using hz) with h₁|h₂
    · exact lift_order b e w ((label_of_input w h₁).trans hs.symm) (hb z h₁)
    · exact hbit b hx z (label_of_input w h₂)
  · obtain ⟨bit,hbit⟩ := choose_side e w x e.1 ((same_after e w hs).trans hjoin.symm)
      (fun hh => he (hh.symm.trans hs))
    apply fix_bit h bit
    intro b hb hx z hz
    rcases Finset.mem_union.mp (show z∈inputs w e.1∪inputs w e.2 from by simpa [inputs] using hz) with h₁|h₂
    · exact hbit b hx z (label_of_input w h₁)
    · exact lift_order b e w ((label_of_input w h₂).trans hs.symm) (hb z h₂)

/-- At the first common merger, an untouched receiver retains only
inputs from its old side. One bit puts all of them below the source. -/
theorem birth_certificate (e : V×V) (w : List (V×V)) {x y : V}
    (hs : label (e::w) x=label (e::w) y) (hne : label w x≠label w y) (ht : ¬touched e y) :
    certified (e::w) x y := by
  obtain ⟨a,ha⟩ := choose_side e w x y hs hne
  refine ⟨{w.length},singleton_subset_iff.mpr (mem_range.mpr (Nat.lt_succ_self _)),fun _ => a,
    by simp only [card_singleton]; omega,?_⟩
  intro b hb z hz
  rw [inputs,if_neg (show ¬(y=e.1 ∨ y=e.2) from ht)] at hz
  exact ha b (hb _ (mem_singleton_self _)) z (label_of_input w hz)

#print axioms touched_certificate
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
