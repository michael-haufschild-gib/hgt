import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Snapshots
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.SingleChange

/-!
# The least possible response to adding one binary interaction

At an arbitrary date, a pure d-site term of size r produces a
quantified change independent of the background table whenever
that term was previously absent. The optimum is exact even with
unbounded spectra, arbitrary winding, and all populations available.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling Real

variable {V : Type*} [DecidableEq V] {s : Finset V}

/-- Shift only the configurations answering yes throughout s. -/
def addTerm (E : Finset V → ℝ) (s : Finset V) (r : ℝ) :=
  perturb E (fun x => s ⊆ x) r

private def orientation (s x : Finset V) :=
  -((-1 : ℝ) ^ s.card) * (-1) ^ (x ∩ s).card

private theorem orientation_unit (s x : Finset V) : |orientation s x| = 1 := by
  simp only [orientation,abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul]

omit [DecidableEq V] in
private theorem marked (s : Finset V) : s ∈ s.powerset :=
  mem_powerset.mpr (Subset.refl _)

private theorem opposite (s : Finset V) (i) (h : i ∈ s.powerset.erase s) : ¬s ⊆ i := by
  obtain ⟨n,p⟩ := mem_erase.mp h
  exact fun a => n (Subset.antisymm (mem_powerset.mp p) a)

private theorem corners (s : Finset V) : (s.powerset.erase s).card = 2 ^ s.card - 1 := by
  rw [card_erase_of_mem (marked s),card_powerset]

variable [Fintype V]

/-- Exactly one coefficient changes. The sign records the chosen
orientation of the alternating evaluation. -/
theorem addTerm_detuning (E : Finset V → ℝ) (s u : Finset V) (r : ℝ) :
    finiteTorusCharacterDetuning (contrast u) (addTerm E s r) =
      finiteTorusCharacterDetuning (contrast u) E +
      if u = s then (-1 : ℝ) ^ u.card * r else 0 := by
  have e : addTerm E s r = E + energy {s} (fun _ => r) := by
    funext x
    simp [addTerm,perturb,energy]
  have k := contrast_detuning {s} (fun _ => r) u
  simp only [mem_singleton] at k
  rw [e,← k]
  simp only [finiteTorusCharacterDetuning,Pi.add_apply,mul_add,sum_add_distrib]

private theorem missing_iff (E : Finset V → ℝ) (s : Finset V) :
    Missing s (s.powerset.erase s) (orientation s) E ↔
      finiteTorusCharacterDetuning (contrast s) E = 0 := by
  let p := (-1 : ℝ) ^ s.card
  have sq : p * p = 1 := by unfold p; rw [← mul_pow]; simp
  have nz : p ≠ 0 := pow_ne_zero _ (by norm_num)
  have eq : (∑ i ∈ s.powerset.erase s, orientation s i * E i) =
      E s - p * finiteTorusCharacterDetuning (contrast s) E := by
    have row (i) (a : i ∈ s.powerset.erase s) :
        orientation s i * E i = -p * ((-1 : ℝ) ^ i.card * E i) := by
      have b := mem_powerset.mp (mem_erase.mp a).2
      have v : i ∩ s = i := by
        ext x
        exact ⟨fun h => (mem_inter.mp h).1,fun h => mem_inter.mpr ⟨h,b h⟩⟩
      rw [orientation,v,mul_assoc]
    rw [sum_congr rfl row,← mul_sum,sum_erase_eq_sub (marked s),origin_detuning]
    simp only [difference,union_empty]
    change -p * (_ - p * E s) = _
    rw [mul_sub,← mul_assoc (-p) p (E s),neg_mul p p,sq]
    ring
  rw [Missing,eq]
  constructor
  · intro h
    exact (mul_eq_zero.mp (show p * finiteTorusCharacterDetuning (contrast s) E = 0 by
      linarith only [h])).resolve_left nz
  intro e
  rw [e,mul_zero,sub_zero]

private theorem sum_orientation (h : s.Nonempty) :
    ∑ i ∈ s.powerset.erase s, orientation s i = 1 := by
  have e : finiteTorusCharacterDetuning (contrast s) (fun _ => 1) = 0 := by
    simp only [finiteTorusCharacterDetuning,mul_one,← Int.cast_sum,
      show ∑ i, contrast s i = 0 from contrast_balanced h,Int.cast_zero]
  have a := (missing_iff _ _).mpr e
  unfold Missing at a
  simpa only [mul_one] using a.symm

/-- A table factoring through the active sites and having zero
top contrast uses only proper subsets of those sites. -/
private theorem proper_model (E : Finset V → ℝ) (s : Finset V)
    (projects : E ∘ (fun i => i ∩ s) = E)
    (zero : finiteTorusCharacterDetuning (contrast s) E = 0) :
    Fits (s.powerset.erase s) E := by
  apply (fits_iff _ _).mpr
  intro u h
  by_cases a : u = s
  · rwa [a]
  have n : ¬u ⊆ s := fun e => h (mem_erase.mpr ⟨a,mem_powerset.mpr e⟩)
  have g : send (fun i => i ∩ s) (contrast u) = 0 := by
    apply all_tallies_zero
    intro v
    rw [projected_tally,tally_contrast]
    by_cases e : v = u
    · subst v
      rw [if_neg n]
    rw [if_neg e,ite_self]
  rw [← projects,← send_detuning,g]
  simp [finiteTorusCharacterDetuning]

omit [Fintype V] in
private theorem projects (s : Finset V) (r t : ℝ) :
    let E := attainingEnergy (fun x => s ⊆ x) (orientation s) (s.powerset.erase s).card r t
    E ∘ (fun i => i ∩ s) = E := by
  funext i
  have a : s ⊆ i ∩ s ↔ s ⊆ i :=
    ⟨fun h _ p => (mem_inter.mp (h p)).1,fun h _ p => mem_inter.mpr ⟨h p,p⟩⟩
  have b : i ∩ s ∩ s = i ∩ s := by
    ext x
    simp only [mem_inter,and_assoc,and_self]
  simp only [Function.comp_apply,attainingEnergy,orientation,a,b]

/-- A balanced pair is always optimal for a single interaction,
at any strength or time, on any background. -/
theorem optimal_pair (E : Finset V → ℝ) (s : Finset V) (r t : ℝ) :
    ∃ i j, Probability (pair i j) ∧ ∀ w : Finset V → ℝ, Probability w →
      |snapshot w (addTerm E s r) t - snapshot w E t| ≤
        |snapshot (pair i j) (addTerm E s r) t - snapshot (pair i j) E t| := by
  simp only [snapshot_eq]
  exact best_pair E (fun x => s ⊆ x) r t

/-- Exact minimax over every background missing this term. A pair
inside the active face suffices. The worst case itself only needs
proper subfaces, and all normalized preparations obey its upper bound. -/
theorem single_change_minimax (h : s.Nonempty) (r t : ℝ) :
    (∀ E : Finset V → ℝ, finiteTorusCharacterDetuning (contrast s) E = 0 →
      ∃ i ∈ s.powerset.erase s, leastChange (2^s.card-1) (t*r/2) ≤
        |snapshot (pair s i) (addTerm E s r) t - snapshot (pair s i) E t|) ∧
    (∃ E : Finset V → ℝ, Fits (s.powerset.erase s) E ∧
      ∀ w : Finset V → ℝ, Probability w →
        |snapshot w (addTerm E s r) t - snapshot w E t| ≤ leastChange (2^s.card-1) (t*r/2)) := by
  simp only [snapshot_eq,← corners s]
  have yes : s ⊆ s := Subset.refl _
  have unit := sum_orientation h
  have sign := orientation_unit s
  constructor
  · intro E a
    exact forced_change (A := fun x => s ⊆ x) yes (opposite s) unit sign
      ((missing_iff _ _).mpr a) r t
  obtain ⟨old,upper⟩ := attaining_change (A := fun x => s ⊆ x) yes (opposite s) unit sign r t
  exact ⟨_,proper_model _ _ (projects s r t) ((missing_iff _ _).mp old),upper⟩

/-- Exact finite-time blind spots. No restrictions on the other
interaction coefficients or on their arithmetic are imposed. -/
theorem invisible_iff (E : Finset V → ℝ) (s : Finset V) (r t : ℝ)
    (zero : finiteTorusCharacterDetuning (contrast s) E = 0) :
    (∀ w : Finset V → ℝ, Probability w → snapshot w (addTerm E s r) t = snapshot w E t) ↔
      s = ∅ ∨ ∃ k : ℤ, (k : ℝ) * π = t*r/2 := by
  constructor
  · intro h
    by_cases q : s = ∅
    · exact .inl q
    have a := nonempty_iff_ne_empty.mpr q
    obtain ⟨i,b,le⟩ := (single_change_minimax a r t).1 E zero
    have p : 0 < 2 ^ s.card - 1 := by
      rw [← corners]
      exact card_pos.mpr ⟨i,b⟩
    rw [h _ (pair_probability _ _),sub_self,abs_zero] at le
    exact .inr ((least_zero _ p).mp (le_antisymm le (least_nonnegative _ p)))
  rintro (q|q)
  · subst s
    apply all_preparations_iff.mpr
    intro i j
    rw [pair_snapshot,pair_snapshot]
    simp [reading,addTerm,perturb]
  intro w hw
  rw [snapshot_eq,snapshot_eq]
  have l := shift_bound hw E (fun i => s ⊆ i) r t
  rw [sin_eq_zero_iff.mpr q,abs_zero] at l
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm l (abs_nonneg _)))

#print axioms invisible_iff
#print axioms addTerm_detuning
#print axioms optimal_pair
#print axioms single_change_minimax

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
