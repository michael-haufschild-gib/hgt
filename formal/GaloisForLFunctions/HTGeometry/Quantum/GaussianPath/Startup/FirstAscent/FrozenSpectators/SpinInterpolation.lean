import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.OppositeConfigurations

/-! # Interpolating the classical energies while keeping prescribed spins fixed -/

open Finset
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
open SpanningDensity ReturnSpacing.PhysicalComponents
noncomputable section

/-- A single-spin interpolation crosses any intermediate energy to within
one spin move. Coordinates that agree at the endpoints stay fixed. -/
theorem fibre_intermediate {N : ℕ} (E : (Fin N→Bool)→ℝ) {x y : Fin N→Bool}
    (S : Finset (Fin N)) (hxy : ∀ i∈S, x i=y i) {d B : ℝ}
    (hlo : E x≤d) (hhi : d≤E y) (hB : 0≤B)
    (hmove : ∀ (u v : Fin N→Bool) (i : Fin N), (∀ j, j≠i → u j=v j) → |E u-E v|≤B) :
    ∃ z : Fin N→Bool, (∀ i∈S, z i=x i) ∧ |E z-d|≤B := by
  let z (m : ℕ) (i : Fin N) := if i.val < m then y i else x i
  have h0 : z 0=x := by funext i; simp [z]
  have hN : z N=y := by funext i; simp [z,i.isLt]
  have hex : ∃ m : ℕ, d≤E (z m) := ⟨N,hN ▸ hhi⟩
  let m := Nat.find hex
  have hm : d≤E (z m) := Nat.find_spec hex
  have hmN : m≤N := Nat.find_min' hex (hN ▸ hhi)
  have hfixed (i : Fin N) (hi : i∈S) : z m i=x i := by
    dsimp only [z]
    split
    · exact (hxy i hi).symm
    · rfl
  refine ⟨z m,hfixed,?_⟩
  rcases Nat.eq_zero_or_pos m with hz|hp
  · rw [hz,h0] at hm ⊢
    rw [le_antisymm hlo hm,sub_self,abs_zero]
    exact hB
  · let i : Fin N := ⟨m-1,by omega⟩
    have hprev : E (z (m-1))<d := lt_of_not_ge (Nat.find_min hex (by omega : m-1 < m))
    have hdiff := hmove (z m) (z (m-1)) i (by
      intro j hne
      have hj : j.val≠m-1 := fun he => hne (Fin.ext he)
      have hiff : j.val < m ↔ j.val < m-1 := by omega
      simp only [z,hiff])
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith only [(abs_le.mp hdiff).2,hprev]

private def filled {N : ℕ} (S : Finset (Fin N)) (b : Bool) (x : Fin N→Bool) :
    Fin N→Bool := fun i => if i∈S then b else x i

/-- With either all fixed spins up or all fixed spins down, the free
spins have energy range at least twice their total absolute longitudinal
field. Averaging the two fixed signs eliminates every boundary bond. -/
theorem fibre_energy_width {n : ℕ} (u : PathShell n) (S : Finset (Fin (n+2))) :
    ∃ x y : Fin (n+2)→Bool, (∀ i∈S, x i=y i) ∧
      2*(∑ i∈Sᶜ, |u (.inl (i,2))|)≤pathDiagEnergy u y-pathDiagEnergy u x := by
  classical
  let v (i : Fin (n+2)) := decide (u (.inl (i,2))<0)
  let x (b : Bool) := filled S b v
  let y (b : Bool) := filled S b (fun i => !(v i))
  have hx (b : Bool) : (fun i => !(x b i))=y (!b) := by
    funext i; by_cases h : i∈S <;> simp [x,y,filled,h]
  have h₁ := opposite_energy u (x false)
  have h₂ := opposite_energy u (x true)
  rw [hx] at h₁ h₂
  have hsum : (∑ i, u (.inl (i,2))*spin (x false i))+
      (∑ i, u (.inl (i,2))*spin (x true i))=2*∑ i∈Sᶜ, |u (.inl (i,2))| := by
    have hc : Sᶜ=univ.filter (fun i => i∉S) := by ext i; simp
    rw [←sum_add_distrib,hc,Finset.sum_filter,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈S
    · simp [x,filled,hi,spin]
    · by_cases hn : u (.inl (i,2))<0
      · simp [x,filled,hi,v,hn,spin,abs_of_neg hn,two_mul]
      · simp [x,filled,hi,v,hn,spin,abs_of_nonneg (le_of_not_gt hn),two_mul]
  have hw : ∃ b : Bool, 2*∑ i∈Sᶜ, |u (.inl (i,2))|≤pathDiagEnergy u (x b)-pathDiagEnergy u (y b) := by
    by_contra! hh
    have hf := hh false
    have ht := hh true
    simp only [Bool.not_false,Bool.not_true] at h₁ h₂
    linarith only [h₁,h₂,hsum,hf,ht]
  obtain ⟨b,hb⟩ := hw
  exact ⟨y b,x b,fun i hi => by simp [x,y,filled,hi],hb⟩

#print axioms fibre_energy_width
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
