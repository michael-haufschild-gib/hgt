import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Intervals

/-! # Summable exceptional probabilities for lists of spectral clocks

The field, direction and affine approximation are tested once for
the entire list. Only the length of the bad angular set is summed
over the forecasts. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open FiniteDates Dephasing.PairedFields OrderedResponse Repulsion UniformResponse
open Orbit Retimed
variable {n : ℕ}
open SpectralEdge

abbrev Slots (n : ℕ) := Fin (Orbit.count (n+2))

def anyEvent (c : Slots n → Reading n) (u : Slots n → ℝ) :=
  ⋃ j, event (c j) (u j)

theorem list_price {K : ℕ} (hk : 4096 ≤ K) :
    (Orbit.count K:ℝ)*(1/(2:ℝ)^(K/16)) ≤ 1/(K:ℝ)^2 := by
  have hp : 0 < K := by omega
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh : Orbit.count K*K^2 ≤ 2^(K/16) := by
    apply (Nat.mul_le_mul_left (Orbit.count K) (square_price K)).trans
    rw [Orbit.count,←pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast hh

theorem size (x : Coeff n) (hk : 4096 ≤ n+2) (hx : prepared n x) :
    mass x ≤ ((n+2:ℕ):ℝ)^2 := by
  let K := n+2
  let y := fun i => x (pathCoeffEquiv n i)
  have hm : (∑ i, |y i|) = mass x := Equiv.sum_comp (pathCoeffEquiv n) (fun l => |x l|)
  have hn : (Fintype.card (Coordinates K):ℝ) ≤ 12*(K:ℝ) := by exact_mod_cast Polar.size n
  have hK : 4096 ≤ (K:ℝ) := by exact_mod_cast hk
  have he : Disorder.energy y ≤ 64*(K:ℝ) := hx.2.1
  rw [←hm]
  apply (Disorder.mass_le y).trans
  change Disorder.energy y + (Fintype.card (Coordinates K):ℝ) ≤ (K:ℝ)^2
  rw [sq]
  linarith only [he,hn,hK,mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg K)]

private theorem many (x y : Coeff n) (hk : 4096 ≤ n+2) (hx : prepared n x) (hy : prepared n y)
    (hr : ∀ z, rise variation x z ≤ UniformResponse.rate n*mass z^2)
    (hgood : Avoids x y) (c : Slots n → Reading n) (hc : ∀ j, mass (c j) ≤ 2^(n+2))
    {L : ℝ} (hl : deadline (n+2) ≤ L)
    (u : Slots n → ℝ) (hu : ∀ j, u j ∈ Icc L (2^(n+2)*L)) :
    (fun i => (x i,y i)) ∉ heavy (anyEvent c u) (radiusAt (n+2) L) (1/((n+2:ℕ):ℝ)^2) := by
  let K := n+2
  let z : FieldPair n := fun i => (x i,y i)
  let R := radiusAt K L
  let P (j) := angularSection (event (c j) (u j)) R z
  have hr' : 0 < R := (radius_bounds
    ((by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega : 2≤n+2)))
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hl).2.1
  have hsub : angularSection (anyEvent c u) R z ⊆ ⋃ j, P j := by
    rintro ρ ⟨hρ,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j,hρ,hj⟩
  have hfin : volume (⋃ j, P j) ≠ ⊤ :=
    measure_ne_top_of_subset (iUnion_subset fun _ _ h => h.1) measure_Icc_lt_top.ne
  change ¬(1/(K:ℝ)^2)*R < volume.real (angularSection (anyEvent c u) R z)
  apply not_lt.mpr
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le P).trans _)
  have hj (j) : volume.real (P j) ≤ 1/(2:ℝ)^(K/16)*R :=
    angular_price x y hk (size x hk hx) (size y hk hy) hr hgood (c j) (hc j) hl (hu j)
  apply (Finset.sum_le_sum fun j _ => hj j).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (list_price hk) hr'.le

/-- One exception estimate applies simultaneously to any countable
catalogue of clocks, including clocks on unrelated time scales. -/
theorem outside_price :
    ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let K := n+2
      ∀ A : Set (FieldPair n), MeasurableSet A →
      (∀ (x y : Coeff n), prepared n x → prepared n y →
        (∀ z, rise variation x z ≤ UniformResponse.rate n*mass z^2) →
        Avoids x y → (fun i => (x i,y i)) ∉ A) →
      (pairLaw n).real A ≤ (679+2*Disorder.factor)*(1/(K:ℝ)^2) := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [section_price,eventually_ge_atTop 4096,
    eventually_ge_atTop (128*(3*F.card+1))] with k hp hk hk'
  intro n K A ha hA
  have hK : 4096 ≤ n+2 := by unfold n; omega
  let b := 1/(K:ℝ)^2
  let B := {x | ¬prepared n x}
  let C := {x : Coeff n | ∃ y, UniformResponse.rate n*mass y^2 < rise variation x y}
  have hb : 0 ≤ b := by unfold b; positivity
  have hslice (x : Coeff n) (h : x ∉ B ∪ C) :
      (fieldLaw n).real {y | (fun i => (x i,y i)) ∈ A} ≤ (fieldLaw n).real B+b := by
    have hx : prepared n x := not_not.mp (fun he => h (Or.inl he))
    have hs : ∀ z, rise variation x z ≤ UniformResponse.rate n*mass z^2 :=
      fun z => le_of_not_gt fun he => h (Or.inr ⟨z,he⟩)
    apply le_trans _ ((measureReal_union_le B {y | ¬Usable x y}).trans
      (add_le_add le_rfl (price_full x hx)))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy
    by_cases hB : prepared n y
    · right
      intro hg
      have hgood := Retimed.windows x y F hf (by unfold n; omega) hK hs
        (size x hK hx) (size y hK hB) hg
      exact hA x y hx hB hs hgood hy
    exact Or.inl hB
  have hm := sliced_field_bound A ha (B ∪ C) (add_nonneg measureReal_nonneg hb) hslice
  apply hm.trans ((add_le_add (measureReal_union_le B C) le_rfl).trans _)
  have hB : (fieldLaw n).real B ≤ (147+Disorder.factor)*b := hp
  have hC : (fieldLaw n).real C ≤ 384*b := spread_tail n
  change (fieldLaw n).real B+(fieldLaw n).real C+((fieldLaw n).real B+b) ≤
    (679+2*Disorder.factor)*b
  linarith only [hB,hC]

theorem price :
    ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let K := n+2
      ∀ c : Slots n → Reading n, (∀ j, mass (c j) ≤ 2^K) →
      ∀ L : ℝ, deadline K ≤ L →
      ∀ u : Slots n → ℝ, (∀ j, u j ∈ Icc L (2^K*L)) →
      (fieldLaw n).real (anyEvent c u) ≤ (680+2*Disorder.factor)*(1/(K:ℝ)^2) := by
  filter_upwards [outside_price,eventually_ge_atTop 4096] with k hp hk
  intro n K c hc L hl u hu
  have hK : 4096 ≤ n+2 := by unfold n; omega
  let R := radiusAt K L
  let b := 1/(K:ℝ)^2
  let A := anyEvent c u
  have hb : 0 ≤ b := by unfold b; positivity
  have hr : 0 < R := (radius_bounds
    ((by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega : 2≤n+2)))
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hl).2.1
  have ha : MeasurableSet A := MeasurableSet.iUnion fun j => measurable_event (c j) (u j)
  have hm := hp _ (measurable_heavy ha R b)
    (fun x y hx hy hs hg => many x y hK hx hy hs hg c hc hl u hu)
  apply (transfer ha hr hb).trans
  exact (add_le_add le_rfl hm).trans_eq (by unfold b K n; ring)

#print axioms outside_price
#print axioms price

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
