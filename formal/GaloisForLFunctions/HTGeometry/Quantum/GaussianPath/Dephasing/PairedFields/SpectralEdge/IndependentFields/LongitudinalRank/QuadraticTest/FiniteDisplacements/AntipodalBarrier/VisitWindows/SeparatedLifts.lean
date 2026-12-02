import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Winding labels on compact strips of admissible observations -/

open Set
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

/-- If a compact set of admissible observations projects onto a connected
field interval, two winding classes at its ends force two distinct winding
classes at a single field. Dates need not vary continuously. -/
theorem separated_lifts_share_field {Q : Set (ℝ×ℝ)} (hQ : IsCompact Q)
    {I : Set ℝ} (hI : IsPreconnected I) (hcover : I ⊆ Prod.fst '' Q)
    {g : ℝ×ℝ→ℝ} (hg : Continuous g) {e : ℝ}
    (hlifts : ∀ z∈Q, ∃ l : ℤ, |g z-(l:ℝ)|≤e)
    {z₀ z₁ : ℝ×ℝ} (h₀ : z₀∈Q) (h₁ : z₁∈Q) (h₀I : z₀.1∈I) (h₁I : z₁.1∈I)
    (hmove : 1 < |g z₁-g z₀|) :
    ∃ x∈I, ∃ t u : ℝ, (x,t)∈Q ∧ (x,u)∈Q ∧ 1-2*e≤|g (x,u)-g (x,t)| := by
  obtain ⟨m,hm⟩ := hlifts z₀ h₀
  let f (z : ℝ×ℝ) := |g z-(m:ℝ)|
  have hf : Continuous f := (hg.sub continuous_const).abs
  let A := Q ∩ {z | f z ≤ e}
  let B := Q ∩ {z | 1-e ≤ f z}
  have hA : IsCompact A := hQ.inter_right (isClosed_le hf continuous_const)
  have hB : IsCompact B := hQ.inter_right (isClosed_le continuous_const hf)
  have hab (z) (hz : z∈Q) : z∈A ∨ z∈B := by
    obtain ⟨l,hl⟩ := hlifts z hz
    by_cases he : l=m
    · subst l
      exact Or.inl ⟨hz,hl⟩
    right
    have hdist : (1:ℝ)≤|(l:ℝ)-(m:ℝ)| := by
      have hp := abs_pos.mpr (sub_ne_zero.mpr he)
      have hi : (1:ℤ) ≤ |l-m| := by omega
      exact_mod_cast hi
    have ht := abs_sub_le (l:ℝ) (g z) (m:ℝ)
    rw [abs_sub_comm (l:ℝ) (g z)] at ht
    refine ⟨hz,?_⟩
    change 1-e≤|g z-(m:ℝ)|
    linarith only [hdist,ht,hl]
  have hc : I ⊆ Prod.fst '' A ∪ Prod.fst '' B := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hcover hx
    exact (hab z hz).imp (fun h => ⟨z,h,rfl⟩) (fun h => ⟨z,h,rfl⟩)
  have hend : z₁∈B := by
    refine ⟨h₁,?_⟩
    have ht := abs_sub_le (g z₁) (m:ℝ) (g z₀)
    rw [abs_sub_comm (m:ℝ)] at ht
    change 1-e≤|g z₁-(m:ℝ)|
    linarith only [hm,ht,hmove]
  obtain ⟨x,hx,⟨⟨y,t⟩,hyt,hye⟩,⟨⟨v,u⟩,hvu,hve⟩⟩ :=
    isPreconnected_closed_iff.mp hI _ _ (hA.image continuous_fst).isClosed
      (hB.image continuous_fst).isClosed hc ⟨z₀.1,h₀I,z₀,⟨h₀,hm⟩,rfl⟩ ⟨z₁.1,h₁I,z₁,hend,rfl⟩
  change y=x at hye
  change v=x at hve
  subst y v
  have ht := abs_sub_le (g (x,u)) (g (x,t)) (m:ℝ)
  have hnear : |g (x,t)-(m:ℝ)|≤e := hyt.2
  have hfar : 1-e≤|g (x,u)-(m:ℝ)| := hvu.2
  exact ⟨x,hx,t,u,hyt.1,hvu.1,by linarith only [ht,hnear,hfar]⟩

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
