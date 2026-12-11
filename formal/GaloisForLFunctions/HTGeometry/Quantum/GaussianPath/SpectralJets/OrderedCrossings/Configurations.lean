import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.DomainWalls
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SeparatedSlopes

/-! # Terminal-spin coordinates for a diagonal Ising pencil -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open Doublets
noncomputable section

/-- S records the sites whose spins differ from the terminal spin. -/
def spins {n : ℕ} (S : Finset (Fin n)) (p : Bool) : Fin (n+1)→Bool :=
  Fin.snoc (fun i => if i∈S then !p else p) p

def mask {n : ℕ} (v : Fin (n+1)→Bool) : Finset (Fin n) :=
  univ.filter fun i => v i.castSucc≠v (Fin.last n)

/-- The terminal spin and disagreement set index all configurations exactly. -/
def spinEquiv (n : ℕ) : (Finset (Fin n)×Bool) ≃ (Fin (n+1)→Bool) where
  toFun x := spins x.1 x.2
  invFun v := (mask v,v (Fin.last n))
  left_inv := by
    rintro ⟨S,p⟩
    refine Prod.ext ?_ (by simp [spins])
    ext i
    by_cases h : i∈S <;> cases p <;> simp [mask,spins,h]
  right_inv v := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [spins]
    | cast i =>
      cases h₁ : v i.castSucc <;> cases h₂ : v (Fin.last n) <;> simp [spins,mask,h₁,h₂]

/-- Counts the domain walls for either choice of terminal spin. -/
def wallCount {n : ℕ} (S : Finset (Fin n)) := (univ.filter fun e => walls (spins S false) e=true).card

private theorem complement_spins {n : ℕ} (S : Finset (Fin n)) : spins S true=reverseSpins (spins S false) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [spins,reverseSpins]
  | cast j => by_cases h : j∈S <;> simp [spins,reverseSpins,h]

theorem same_walls {n : ℕ} (S : Finset (Fin n)) (p : Bool) : walls (spins S p)=walls (spins S false) := by
  cases p with
  | false => rfl
  | true => exact (walls_eq_iff ..).mpr (Or.inr (complement_spins S))

theorem wallCount_le {n : ℕ} (S : Finset (Fin n)) : wallCount S≤n := by
  simpa only [wallCount,Fintype.card_fin] using (card_le_univ (univ.filter fun e => walls (spins S false) e=true))

theorem wallCount_pos {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) : 0<wallCount S := by
  by_contra! hn
  have hz : (univ.filter fun e => walls (spins S false) e=true)=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hw : walls (spins S false)=walls (fun _ => false) := by
    funext i
    have he : walls (spins S false) i≠true := fun h => notMem_empty i (hz ▸ (mem_filter.mpr ⟨mem_univ i,h⟩))
    simpa only [walls,Bool.false_xor] using Bool.eq_false_of_not_eq_true he
  rcases (walls_eq_iff ..).mp hw with h|h
  · obtain ⟨i,hi⟩ := hS
    have hh := congrFun h i.castSucc
    simp [spins,hi] at hh
  · have hh := congrFun h (Fin.last n)
    simp [spins,reverseSpins] at hh

/-- One bounded field vector makes every signed nonconstant line cross zero
at a distinct time when its slope is the number of domain walls. -/
theorem distinct_crossings (n : ℕ) :
    ∃ h : Fin (n+1)→ℕ, (∀ i, 0<h i ∧ h i≤(2^(n+1))^2) ∧
      Function.Injective (fun x : {S : Finset (Fin (n+1)) // S.Nonempty}×Bool =>
        (if x.2 then -(∑ i∈x.1.val,(h i:ℝ)) else ∑ i∈x.1.val,(h i:ℝ))/(wallCount x.1.val)) := by
  let b (S : Finset (Fin (n+1))) := max 1 (wallCount S)
  obtain ⟨h,hh,hsep⟩ := separated_fields n b (fun S => zero_lt_one.trans_le (le_max_left ..))
  have hpos (S : {S : Finset (Fin (n+1)) // S.Nonempty}) : (0:ℝ)<∑ i∈S.val,(h i:ℝ) :=
    sum_pos (fun i _ => Nat.cast_pos.mpr (hh i).1) S.property
  have hb (S : {S : Finset (Fin (n+1)) // S.Nonempty}) : b S.val=wallCount S.val :=
    max_eq_right (wallCount_pos S.property)
  have hden (S : {S : Finset (Fin (n+1)) // S.Nonempty}) : 0<(wallCount S.val:ℝ) := Nat.cast_pos.mpr (wallCount_pos S.property)
  have hin (S T : {S : Finset (Fin (n+1)) // S.Nonempty})
      (he : (∑ i∈S.val,(h i:ℝ))/(wallCount S.val)=(∑ i∈T.val,(h i:ℝ))/(wallCount T.val)) : S=T := by
    apply Subtype.ext
    by_contra hn
    apply hsep _ _ hn
    rw [hb S,hb T,mul_comm (wallCount T.val),mul_comm (wallCount S.val)]
    exact_mod_cast (div_eq_div_iff (hden S).ne' (hden T).ne').mp he
  refine ⟨h,hh,?_⟩
  rintro ⟨S,p⟩ ⟨T,q⟩ he
  have h₁ := div_pos (hpos S) (hden S)
  have h₂ := div_pos (hpos T) (hden T)
  cases p <;> cases q <;> simp only [Bool.false_eq_true,if_false,if_true,neg_div] at he
  · exact Prod.ext (hin S T he) rfl
  · linarith only [he,h₁,h₂]
  · linarith only [he,h₁,h₂]
  · exact Prod.ext (hin S T (neg_injective he)) rfl

#print axioms distinct_crossings
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
