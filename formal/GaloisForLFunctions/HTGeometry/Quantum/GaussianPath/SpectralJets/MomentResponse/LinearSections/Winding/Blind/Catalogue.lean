import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Nulls
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Price

/-! # All scales and a countable choice of spectral readings

The clocks can be specified after both chains are known. Only the
angular parameter is hidden. The same exceptional set covers the
whole catalogue before making any selections. -/

open Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section
open Dephasing.PairedFields
variable {n : ℕ}
open OrderedResponse UniformResponse Repulsion Orbit Retimed FiniteDates

abbrev Request (n : ℕ) :=
  {q : Reading n × ℝ // mass q.1 ≤ 2^(n+2) ∧ deadline (n+2) ≤ q.2}

def target (q : Request n) := event q.val.1 q.val.2
def scale (q : Request n) := radiusAt (n+2) q.val.2
def cost (n : ℕ) := 1/(2:ℝ)^((n+2)/16)

private theorem ranges (q : Request n) :
    0 < scale q ∧ scale q ≤ 1/2 ∧
    q.val.2 ∈ Icc q.val.2 (2^(n+2)*q.val.2) := by
  have hd : (4:ℝ) ≤ 2^(n+2) := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₁ : (1:ℝ) ≤ 2^(n+2) := one_le_pow₀ (by norm_num)
  obtain ⟨hL,hR,h,_⟩ := radius_bounds hd (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 2)) q.property.2
  refine ⟨hR,?_,le_rfl,le_mul_of_one_le_left hL.le h₁⟩
  rw [le_div_iff₀' two_pos]
  have hl : (2:ℝ) ≤ ((2:ℝ)^(n+2))^9 :=
    (by linarith only [hd] : (2:ℝ) ≤ 2^(n+2)).trans
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ h₁ (by omega)))
  exact (mul_le_mul_of_nonneg_right hl hR.le).trans h

def thick {I : Type} (q : I → Request n) :=
  ⋃ i, heavy (target (q i)) (scale (q i)) (cost n)

private theorem thick_measurable {I : Type} [Countable I] (q : I → Request n) :
    MeasurableSet (thick q) := MeasurableSet.iUnion fun _ =>
  measurable_heavy (measurable_event ..) _ _

private theorem thick_price :
    ∀ᶠ k in atTop, ∀ {I : Type} [Countable I] (q : I → Request (k+1)),
      (pairLaw (k+1)).real (thick q) ≤ (679+2*Disorder.factor)*(1/((k+3:ℕ):ℝ)^2) := by
  filter_upwards [outside_price,eventually_ge_atTop 4096] with k hk hk' I _ q
  apply hk _ (thick_measurable q)
  intro x y hx hy hr hg h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have hK : 4096 ≤ k+1+2 := by omega
  exact (not_lt.mpr (angular_price x y hK (Winding.size x hK hx) (Winding.size y hK hy)
    hr hg _ (q i).property.1 (q i).property.2 (ranges (q i)).2.2)) hi

def attempts {I : Type} (q : I → Request n) (z : Arrays) (i : I) :=
  {a ∈ Icc (0:ℝ) 1 | field n z a ∈ target (q i) ∧ frame n a z ∉ thick q}

theorem attempt_bound {I : Type} (q : I → Request n) (z : Arrays) (i : I) :
    volume.real (attempts q z i) ≤ 16*cost n := by
  have hr := ranges (q i)
  apply over_angles (measurable_event (q i).val.1 (q i).val.2) z hr.1 hr.2.1
    (by unfold cost; positivity) _ (fun _ h => h.1)
  intro a ha
  exact ⟨ha.2.1,fun h => ha.2.2 (mem_iUnion.mpr ⟨i,h⟩)⟩

/-- The same full-measure set of pairs works for every sequence
of lists, without any shared scale across the slots or prefixes. -/
theorem gaussian_catalogue {I : ℕ → Type} [∀ k, Countable (I k)]
    (q : ∀ k, I k → Request (k+1)) :
    ∀ᵐ z ∂twoChains, ∀ f : (k : ℕ) → Slots (k+1) → I k, ∀ᵐ a : ℝ ∂volume,
      a ∈ Icc (0:ℝ) 1 → ∀ᶠ k in atTop, ∀ j,
        field (k+1) z a ∉ target (q k (f k j)) := by
  have hμ := typical (B:=fun k => thick (q k)) (fun k => thick_measurable (q k))
    (679+2*Disorder.factor) (thick_price.mono fun k hk => hk (q k))
  filter_upwards [hμ] with z hz f
  let S k := ⋃ j, attempts (q k) z (f k j)
  have he : ∀ᵐ a : ℝ ∂volume, ∀ᶠ k in atTop, a ∉ S k := by
    apply avoid _ 16
    filter_upwards [eventually_ge_atTop 4096] with k hk
    have hf : volume (S k) ≠ ⊤ :=
      measure_ne_top_of_subset (iUnion_subset fun _ _ h => h.1) measure_Icc_lt_top.ne
    apply (ENNReal.ofReal_toReal hf).symm.le.trans
    apply ENNReal.ofReal_le_ofReal
    apply (measureReal_iUnion_fintype_le (fun j => attempts (q k) z (f k j))).trans
    apply (Finset.sum_le_sum fun j _ => attempt_bound (q k) z (f k j)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (list_price (by omega : 4096 ≤ k+3)) (by norm_num)
  filter_upwards [hz,he] with a ha hh h₀
  filter_upwards [ha h₀,hh] with k hk h' j hj
  exact h' (mem_iUnion.mpr ⟨j,h₀,hj,hk⟩)

#print axioms attempt_bound
#print axioms gaussian_catalogue

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
