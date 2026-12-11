import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.BlockPermutation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.Predicate

/-! # Phase tables controlled by an arbitrary Boolean readout on one block -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
noncomputable section
open Matrix DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases
variable {K m : ℕ} {S : Finset (Fin K)}

private theorem weaken {U : Register K} {a b : ℕ} (h : Realizes a U) (hab : a ≤ b) :
    Realizes b U := by
  obtain ⟨z,hz,C,hC,he⟩ := h
  exact ⟨z,hz,C,hC.trans hab,he⟩

private theorem angle_cap (hK : 2 ≤ K) (T : Finset (Fin K)) (f : Config K → ℝ)
    (hf : DependsOn f (T : Set (Fin K))) :
    Realizes (3*2^T.card) (phases f) := by
  obtain ⟨P,hP,h⟩ := supported_angles hK T f hf
  exact weaken h (by omega)

theorem phases_sum {ι : Type*} (t : Finset ι) (a : ι → Config K → ℝ) {B : ℕ}
    (ha : ∀ i ∈ t, Realizes B (phases (a i))) :
    Realizes (t.card*B) (phases fun x => ∑ i ∈ t, a i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa [phases] using Realizes.one K
  | @insert i t hi ih =>
    have h := (ha i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    rw [← phases_add] at h
    simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm B,
      Finset.sum_insert hi] using h

/-- A binary register index multiplying an arbitrary angle on the opposite block
costs one supported phase per binary digit. -/
theorem binary_times_table (e : Fin m ≃ S) (hK : 2 ≤ K)
    (b : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ) :
    Realizes (m*(3*2^(Sᶜ.card+1)))
      (phases fun x => (Nat.ofBits (blockSplit e x).1 : ℝ) * b (blockSplit e x).2) := by
  classical
  let a (i : Fin m) (x : Config K) :=
    (2:ℝ)^i.val * ((x (e i).val).toNat:ℝ) * b (blockSplit e x).2
  have h (i : Fin m) : Realizes (3*2^(Sᶜ.card+1)) (phases (a i)) := by
    let j := (e i).val
    have hj : j ∉ Sᶜ := by simpa only [Finset.mem_compl,not_not] using (e i).property
    have hd : DependsOn (a i) ((insert j Sᶜ : Finset _) : Set _) := by
      intro x y hxy
      have he : (blockSplit e x).2 = (blockSplit e y).2 := by
        funext l
        exact hxy l.val (Finset.mem_insert_of_mem (Finset.mem_compl.mpr l.property))
      have hb : x (e i).val = y (e i).val := hxy j (Finset.mem_insert_self ..)
      simp only [a,he,hb]
    simpa only [Finset.card_insert_of_notMem hj] using angle_cap hK (insert j Sᶜ) (a i) hd
  have ha := phases_sum Finset.univ a (fun i _ => h i)
  have he (x : Config K) : (∑ i : Fin m, a i x) =
      (Nat.ofBits (blockSplit e x).1 : ℝ) * b (blockSplit e x).2 := by
    rw [SpectralSorting.binary_sum, Nat.cast_sum, Finset.sum_mul]
    simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  simpa only [Finset.card_univ,Fintype.card_fin,he] using ha

/-- Gate budget for a Boolean readout on m small wires controlling an arbitrary
phase table on n other wires. -/
def readoutCost (m n : ℕ) : ℕ :=
  3*2^n + 2*(35*(2^m)^2 + m*(3*2^(n+1)) + 35*(2^m)^2)

theorem boolean_times_table (e : Fin m ≃ S) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (p : Config m → Prop) [DecidablePred p]
    (b : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ) :
    Realizes (readoutCost m Sᶜ.card) (phases fun x =>
      if p (blockSplit e x).1 then b (blockSplit e x).2 else 0) := by
  classical
  obtain ⟨f,g,h⟩ := predicate_binary_readouts p
  let den : ℝ := 2^m
  let rank : ℝ := Fintype.card {y // p y}
  let d (y) := b y / den
  let R (x : Config K) := rank * d (blockSplit e x).2
  have hr : Realizes (3*2^Sᶜ.card) (phases R) := by
    apply angle_cap hK Sᶜ R
    intro x y hxy
    have he : (blockSplit e x).2 = (blockSplit e y).2 :=
      funext fun l => hxy l.val (Finset.mem_compl.mpr l.property)
    simp only [R,he]
  let ang (c : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ) (x : Config K) :=
    (Nat.ofBits (blockSplit e x).1 : ℝ) * c (blockSplit e x).2
  have hg := realizes_block_relabel e hm g (binary_times_table e hK d)
  have hf := realizes_block_relabel e hm f (binary_times_table e hK (fun y => -d y))
  change Realizes _ (phases (ang d ∘ blockPermutation e g)) at hg
  change Realizes _ (phases (ang (fun y => -d y) ∘ blockPermutation e f)) at hf
  have hh := hr.mul (hg.mul hf)
  rw [← phases_add, ← phases_add] at hh
  have he (x : Config K) :
      R x + ((ang d ∘ blockPermutation e g) x + (ang (fun y => -d y) ∘ blockPermutation e f) x) =
        (if p (blockSplit e x).1 then b (blockSplit e x).2 else 0) := by
    let y := (blockSplit e x).1
    have ht := h y
    rw [← SpectralSorting.binary_sum, ← SpectralSorting.binary_sum] at ht
    simp only [Function.comp_apply, ang, blockSplit_perm, R, d]
    have hd : den ≠ 0 := by dsimp [den]; positivity
    by_cases hp : p y
    · rw [if_pos hp] at ht
      rw [if_pos hp]
      have hrank : rank + (Nat.ofBits (g y) : ℝ) = (Nat.ofBits (f y) : ℝ) + den := by
        dsimp only [rank,den]
        exact_mod_cast ht
      change rank * _ + ((Nat.ofBits (g y) : ℝ)*_ + (Nat.ofBits (f y) : ℝ)*_) = _
      field_simp [hd]
      linear_combination b (blockSplit e x).2 * hrank
    · rw [if_neg hp, Nat.add_zero] at ht
      rw [if_neg hp]
      have hrank : rank + (Nat.ofBits (g y) : ℝ) = (Nat.ofBits (f y) : ℝ) := by
        dsimp only [rank,den]
        exact_mod_cast ht
      change rank * _ + ((Nat.ofBits (g y) : ℝ)*_ + (Nat.ofBits (f y) : ℝ)*_) = _
      linear_combination b (blockSplit e x).2 / den * hrank
  simpa only [he,readoutCost,two_mul] using hh

#print axioms boolean_times_table
end
end GaloisForLFunctions.HTGeometry.SeparablePhases
