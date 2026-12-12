import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Polarization

/-! # A detector of fixed relative size with inverse-polynomial probability

The same list of 2K²+1 rotations works for every pair of fields.
A good pair has probability at least half and contributes to
one of the rotated events. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open MeasureTheory Growth Filter
open Disorder (good law)
variable {n : ℕ}

theorem size (n : ℕ) : Fintype.card (Coordinates (n+2)) ≤ 12*(n+2) := by
  rw [Fintype.card_congr (pathCoeffEquiv n)]
  simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem pair_price (hn : 4 ≤ n+2) :
    let K := n+2
    let μ := law (Coordinates K)
    let B := {x | 64*(K:ℝ) ≤ Disorder.energy x}
    let S := {x | ¬factors (x ∘ axis n)}
    (μ.prod μ).real ((S ∪ B) ×ˢ Set.univ ∪ Set.univ ×ˢ B) ≤ 1/2 := by
  intro K μ B S
  have hs : μ.real S ≤ 1/4 := factors_tail (by omega) _ (axis_injective n)
  have hb : μ.real B ≤ 1/16 := by
    apply (Disorder.outside (by omega) (size n)).trans
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (16:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast hn) 2))
  apply (measureReal_union_le ..).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,one_mul,mul_one]
  linarith only [hb,hs,measureReal_union_le (μ:=μ) S B]

theorem good_mass (hn : 4 ≤ n+2) :
    let K := n+2
    1/(8*(K:ℝ)^2) ≤ (law (Coordinates K)).real (good (test n) K (target/4)) := by
  intro K
  let μ := law (Coordinates K)
  let G := good (test n) K (target/4)
  let B := {x : Coordinates K → ℝ | 64*(K:ℝ) ≤ Disorder.energy x}
  let S := {x : Coordinates K → ℝ | ¬factors (x ∘ axis n)}
  let A := ((S ∪ B) ×ˢ (Set.univ : Set (Coordinates K → ℝ)) ∪ Set.univ ×ˢ B)
  let w (j : ℕ) := root (order K)^j
  let F (j) := turn n (w j) ⁻¹' G
  have hw (j) : ‖w j‖ = 1 := by unfold w; rw [norm_pow,root_norm,one_pow]
  have hm (j) : (μ.prod μ).real (F j) = μ.real G :=
    (turn_law n (hw j)).measureReal_preimage (Disorder.open_good ..).measurableSet.nullMeasurableSet
  have hs : Set.univ ⊆ A ∪ ⋃ j ∈ range (order K), F j := by
    rintro ⟨x,y⟩ _
    by_cases hx : x ∈ S ∪ B
    · exact Or.inl (Or.inl ⟨hx,Set.mem_univ _⟩)
    by_cases hy : y ∈ B
    · exact Or.inl (Or.inr ⟨Set.mem_univ _,hy⟩)
    have h : factors (x ∘ axis n) := not_not.mp (fun he => hx (Or.inl he))
    have hx' : Disorder.energy x < 64*(K:ℝ) := lt_of_not_ge (fun he => hx (Or.inr he))
    have hy' : Disorder.energy y < 64*(K:ℝ) := lt_of_not_ge hy
    obtain ⟨j,hj,ht⟩ := rotate x y h
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,?_,ht⟩)
    exact lt_of_le_of_lt (turn_cost (hw j) x y)
      (by linarith only [hx',hy',Nat.cast_nonneg (α:=ℝ) K])
  have hh := (measureReal_mono (μ:=μ.prod μ) hs).trans ((measureReal_union_le ..).trans
    (add_le_add (pair_price hn) (measureReal_biUnion_finset_le _ F)))
  rw [probReal_univ] at hh
  simp_rw [hm] at hh
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have hp : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hk : 0 < (K:ℝ) := zero_lt_one.trans_le hp
  have ho : (order K:ℝ) ≤ 4*(K:ℝ)^2 := by
    unfold order
    push_cast
    linarith only [one_le_pow₀ (n:=2) hp]
  have hu : 1/2 ≤ 4*(K:ℝ)^2*μ.real G :=
    le_trans (by linarith only [hh]) (mul_le_mul_of_nonneg_right ho measureReal_nonneg)
  rw [div_le_iff₀' (by positivity)]
  change 1 ≤ 8*(K:ℝ)^2*μ.real G
  linarith only [hu]

/-- Fixed, dimension-independent base for the physical determinant. -/
def floorBase := Disorder.base (target/4) 40000

theorem floorBase_pos : 0 < floorBase :=
  Disorder.base_pos (div_pos target_pos (by norm_num)) (by norm_num)

theorem detector_tail :
    ∀ᶠ n : ℕ in atTop,
      let K := n+2
      (law (Coordinates K)).real {x | ‖(response n x).det‖ < (floorBase*K)^(K^2)} ≤
        Disorder.factor * (1/(K:ℝ)^2) := by
  filter_upwards [(tendsto_add_atTop_nat 2).eventually Disorder.power,eventually_ge_atTop 2]
    with n h hn
  have hp := h (size n) (div_pos target_pos (by norm_num : (0:ℝ)<4))
    (by norm_num : (0:ℝ)<40000) (test_degree n) (test_bounded n) (good_mass (by omega))
  simpa only [Disorder.value,output,floorBase] using hp

#print axioms good_mass
#print axioms detector_tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
