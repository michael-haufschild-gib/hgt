import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.Band
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.Scale.Weight

/-! # Positive resonant mass in a single large family of energy subsets -/

open Finset Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
noncomputable section

/-- Any sufficiently large subfamily works, uniformly in its choice and in
all phases of the amplitudes. The lower bound uses the ambient binomial
normalization even though only pairs inside this subfamily contribute. -/
theorem cell_band (C M : ℝ) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I=4*n →
      ∀ (E : I → ℝ) (A w : ℝ), 0≤A → A≤C*(4*n) → (∀ i, |E i|≤A) →
      0≤w → w≤2*(11/10:ℝ)^(4*n) →
      let F := (univ : Finset I).powersetCard (2*n)
      let B : ℝ := (4*n).choose (2*n)
      ∀ U⊆F, B≤(U.card:ℝ)*(451/450)^(4*n) →
        ∀ a : Finset I → ℂ, (∀ S∈U, ‖a S‖∈Set.Icc ((199/200)^(2*n)) 1) →
          M*B^2*(9/10)^(4*n)<positiveWindow U a (fun S => ∑ i ∈ S, E i) n w := by
  filter_upwards [weighted_mass_price C M hM (c:=1981/2000) (by norm_num)] with n hn
  intro I _ _ hd E A w hA hAC hE hw hw' F B U hU hsize a ha
  let q := 2*n
  let b := (⌊w*(2*(q:ℝ)*A)⌋₊+1:ℕ)
  have ht := positive_bin_bound U a (fun S => ∑ i ∈ S, E i) n (-(q*A)) (q*A) w hw
    (fun _ hS => subset_mem_band E hE (hU hS)) (fun S hS => (ha S hS).2)
  rw [hd,show (q:ℝ)*A- -(q*A)=2*q*A by ring] at ht
  have hc : (U.card:ℝ)≤B := by
    have h := card_le_card hU
    simpa only [F,B,card_powersetCard,card_univ,hd,Nat.cast_le] using (Nat.cast_le (α:=ℝ)).mpr h
  have hratio : (451/450:ℝ)^(4*n)*(1981/2000)^(2*n)≤(199/200)^(2*n) := by
    rw [show 4*n=2*(2*n) by omega,pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm : B*(1981/2000)^(2*n)≤∑ S ∈ U, ‖a S‖ := calc
    _ ≤ ((U.card:ℝ)*(451/450)^(4*n))*(1981/2000)^(2*n) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ ≤ (U.card:ℝ)*(199/200)^(2*n) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = ∑ _S ∈ U, (199/200:ℝ)^(2*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun S hS => (ha S hS).1
  have hs := pow_le_pow_left₀ (show 0≤B*(1981/2000:ℝ)^(2*n) by dsimp only [B]; positivity) hm 2
  rw [mul_pow,←pow_mul,show 2*n*2=4*n by omega] at hs
  apply hn b _ (Nat.cast_nonneg _) (bin_cap hA hAC hw hw')
  apply (hs.trans ht).trans
  have hcost : (0:ℝ)≤2^n*(3/2)^(4*n) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc hcost) le_rfl)
    (by positivity)

#print axioms cell_band
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
