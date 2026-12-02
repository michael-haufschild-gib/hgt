import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.BoxSupport

/-! # Choosing the number of free centres at the physical date -/

open MeasureTheory Filter Real Finset
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
noncomputable section

/-- Uniformly in the chosen circuit support and the date, enough
untouched boxes remain for one full turn at cost O(1/t) boxes. -/
theorem physical_selection :
    ∃ c>0, ∃ A>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+2:ℕ)
      ∀ (t : ℝ) (D : Finset (Fin (n+2))), A≤N*t → t≤1 → (D.card:ℝ)≤c*N →
        ∃ J : Finset ℕ, J⊆boxes ω ((n+1)/4) \ D.image (fun v => v.val/4) ∧
          π≤(J.card:ℝ)*t ∧ (J.card:ℝ)*t≤π+1 := by
  classical
  obtain ⟨p,hp,hh⟩ := box_density
  let L := π+1
  let c := p/16
  let A := 16*L/p
  have hA : 0<A := by dsimp only [A,L]; positivity
  refine ⟨c,by dsimp only [c]; positivity,A,hA,?_⟩
  filter_upwards [hh] with ω hω
  have hm : Tendsto (fun n : ℕ => (n+1)/4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (4*b)] with n hn
    omega
  filter_upwards [hm.eventually hω,eventually_ge_atTop 8] with n hn hn₈
  intro N t D hdate h₁ hD
  have hN : 0<N := by dsimp only [N]; positivity
  have ht := pos_of_mul_pos_right (hA.trans_le hdate) hN.le
  let B := boxes ω ((n+1)/4)
  let Z := D.image (fun v => v.val/4)
  let R := B \ Z
  have hcard : (R.card:ℝ)+((B∩Z).card:ℝ)=(B.card:ℝ) := by exact_mod_cast card_sdiff_add_card_inter B Z
  have hi : ((B∩Z).card:ℝ)≤D.card := Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)
  have hz : N≤8*((((n+1)/4:ℕ):ℝ)) := by
    dsimp only [N]
    exact_mod_cast (show n+2≤8*((n+1)/4) by omega)
  have hR : p*N/16≤(R.card:ℝ) := by
    have hg := mul_le_mul_of_nonneg_left hz hp.le
    change p*((((n+1)/4:ℕ):ℝ))≤(B.card:ℝ) at hn
    dsimp only [c] at hD
    linarith only [hg,hn,hD,hi,hcard]
  let m := ⌈π/t⌉₊
  have hspan : π≤(m:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hceil := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg pi_pos.le ht.le)).le ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at hceil
  have hL : (m:ℝ)*t≤L := by dsimp only [L]; linarith only [hceil,h₁]
  have hcapacity : L≤(R.card:ℝ)*t := by
    have h := (div_le_iff₀ hp).mp hdate
    nlinarith only [h,mul_le_mul_of_nonneg_right hR ht.le]
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (s:=R)
    (Nat.cast_le.mp ((mul_le_mul_iff_left₀ ht).mp (hL.trans hcapacity)) : m≤R.card)
  exact ⟨J,hJ,hc.symm ▸ hspan,hc.symm ▸ hL⟩

end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
