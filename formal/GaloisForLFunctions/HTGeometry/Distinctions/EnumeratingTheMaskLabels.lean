import GaloisForLFunctions.HTGeometry.Distinctions.WhatOneRepairBuys

/-!
# Exact bit cost of sparse masks and residuals

The binomial sum of the ordered labels gives every rank below the binomial count exactly once. The last label splits the code into two consecutive intervals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

variable {s : Finset ℕ}

/-- Rank of an increasing label list x₁ < ⋯ < xₜ in colex order. -/
def colex (s : Finset ℕ) := ∑ x ∈ s, x.choose (s.filter (· ≤ x)).card

/-- The labels fit in the alphabet of size n. -/
def Fits (s : Finset ℕ) (n : ℕ) := ∀ x ∈ s, x < n

theorem Fits.omits (h : Fits s n) : n ∉ s := fun e => (Nat.lt_irrefl n) (h n e)

theorem Fits.top (h : Fits s n) :
    colex (insert n s) = n.choose (s.card + 1) + colex s := by
  have a : ((insert n s : Finset ℕ).filter (· ≤ n)) = insert n s := by
    apply Finset.filter_eq_self.mpr
    intro x p
    rcases mem_insert.mp p with rfl|p
    · exact le_rfl
    exact (h x p).le
  rw [colex,sum_insert h.omits,a,card_insert_of_notMem h.omits,colex]
  apply congrArg (n.choose (s.card + 1) + ·)
  apply Finset.sum_congr rfl
  intro x p
  rw [filter_insert,if_neg (not_le.mpr (h x p))]

/-- Read the last position of the alphabet first. If it occurs in the
list, subtract the number of lists missing that position. -/
def unrank : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | n + 1, t, z =>
    if z < n.choose t then unrank n t z
    else insert n (unrank n (t - 1) (z - n.choose t))

theorem Fits.round_trip (h : Fits s n) :
    colex s < n.choose s.card ∧ unrank n s.card (colex s) = s := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := Finset.ext fun i => ⟨fun p => (Nat.not_lt_zero i (h _ p)).elim,
      fun p => (Finset.notMem_empty i p).elim⟩
    rw [e]
    simp [colex,unrank]
  | succ n ih =>
    by_cases b : n ∈ s
    · have t : Fits (s.erase n) n := by
        intro x p
        obtain ⟨q,l⟩ := mem_erase.mp p
        have u := h x l
        omega
      obtain ⟨k,w⟩ := ih t
      set u := s.erase n
      have j : insert n u = s := insert_erase b
      suffices colex (insert n u) < n.succ.choose (insert n u).card ∧
          unrank n.succ (insert n u).card (colex (insert n u)) = insert n u by rwa [j] at this
      rw [t.top,card_insert_of_notMem t.omits,Nat.choose_succ_succ,unrank,if_neg (by omega),
        Nat.add_sub_cancel_left,Nat.add_sub_cancel,w]
      exact ⟨by rw [add_comm]; gcongr,rfl⟩
    have l : Fits s n := by
      intro x p
      have q : x ≠ n := fun e => b (e ▸ p)
      have a := h _ p
      omega
    obtain ⟨a,g⟩ := ih l
    rw [unrank,if_pos a,g]
    exact ⟨a.trans_le (Nat.choose_le_choose _ (Nat.le_succ n)),rfl⟩

theorem unrank_valid {z : ℕ} (h : z < n.choose t) :
    Fits (unrank n t z) n ∧ (unrank n t z).card = t ∧ colex (unrank n t z) = z := by
  induction n generalizing t z with
  | zero =>
    cases t with
    | zero =>
      have s : z = 0 := by rw [Nat.choose_zero_right] at h; omega
      simp [s,unrank,Fits,colex]
    | succ t => rw [Nat.choose_zero_succ] at h; omega
  | succ n ih =>
    rw [unrank]
    split
    · rename_i a
      obtain ⟨k,l,p⟩ := ih a
      exact ⟨fun x m => Nat.lt_succ_of_lt (k x m),l,p⟩
    rename_i a
    have m : 0 < t := by
      by_contra q
      have y : t = 0 := by omega
      rw [y,Nat.choose_zero_right] at a h
      exact a h
    rw [Nat.choose_succ_left n t m] at h
    have b : z - n.choose t < n.choose (t - 1) := by omega
    obtain ⟨k,l,p⟩ := ih b
    rw [card_insert_of_notMem k.omits,k.top,l,p,Nat.sub_add_cancel m]
    refine ⟨?_,rfl,by omega⟩
    intro x u
    rcases mem_insert.mp u with rfl|u
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (k x u)

theorem rank_interval {z : ℕ} :
    (∃! s : Finset ℕ, Fits s n ∧ s.card = t ∧ colex s = z) ↔ z < n.choose t := by
  refine ⟨fun ⟨s,⟨h,l,u⟩,_⟩ => by rw [← l,← u]; exact h.round_trip.1,fun h => ?_⟩
  refine ⟨_,unrank_valid h,fun s g => ?_⟩
  rw [← g.2.1,← g.2.2]
  exact g.1.round_trip.2.symm

def bits (n t : ℕ) := Nat.clog 2 (n.choose t)

/-- No fixed-width lossless encoding of arbitrary sets of t labels can
beat the bit width of this rank, even with a different decoder. -/
theorem fixed_width :
    Nonempty ({s : Finset (Fin n) // s.card = t} ↪ (Fin b → Bool)) ↔ bits n t ≤ b := by
  rw [bits,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have e : Fintype.card {s : Finset (Fin n) // s.card = t} = n.choose t := by
    rw [Fintype.card_finset_len,Fintype.card_fin]
  have l : Fintype.card (Fin b → Bool) = 2 ^ b := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← e,← l]
  exact ⟨fun ⟨j⟩ => Fintype.card_le_of_injective _ j.injective,
    Function.Embedding.nonempty_of_card_le⟩

#print axioms Fits.omits
#print axioms Fits.top
#print axioms Fits.round_trip
#print axioms unrank_valid
#print axioms rank_interval
#print axioms fixed_width

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
