import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ControlCost.Times
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Lower
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Upper

/-! # Sharp occupation of every action budget below the threshold

In either bound the only angular scale is the original projective
operator error. The extra cost of approximating pulse words vanishes
before the angular margin in the upper estimate is sent to zero. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open SharpOccupation SpectralJets.PrunedSpectrum
open SpectralJets.PrunedSpectrum.FixedResolution SharpOccupation.FiniteRecords

private theorem small_error {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, 1/(2:ℝ)^(2*K) ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop n] with K hk
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply (div_le_iff₀ hd).mp
  exact hn.le.trans (by exact_mod_cast
    (hk.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : K ≤ 2*K)))))

private theorem record_bounds {K D : ℕ} (H : selfAdjoint (Reg K))
    {A ε a b l : ℝ} (ha : 0 ≤ A) (hε : 0 < ε) (hl : 0 < l) (hb : 0 < b)
    (h : ∀ T ≥ record K, l^D*T < volume.real (times H A ε ∩ Icc a (a+T)) ∧
      volume.real ({u | ∃ v ∈ Icc u (u+1), v ∈ times H A ε} ∩ Icc a (a+T)) < b^D*T) :
    (∀ T ≥ record K, l^D*T < volume.real (times H A ε ∩ Icc a (a+T)) ∧
      volume.real (times H A ε ∩ Icc a (a+T)) < b^D*T) ∧
    ∀ i : ℕ, 0 < i → record K ≤ sampled H A ε a i-a →
      1/b^D < (sampled H A ε a i-a)/i ∧ (sampled H A ε a i-a)/i < 1/l^D := by
  constructor
  · intro T ht
    have hs : times H A ε ⊆ {u | ∃ v ∈ Icc u (u+1), v ∈ times H A ε} :=
      fun u hu => ⟨u,⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩,hu⟩
    exact ⟨(h T ht).1,lt_of_le_of_lt (measureReal_mono (inter_subset_inter_left _ hs)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) (h T ht).2⟩
  · intro i hi hT
    let t := sampled H A ε a
    have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
    have hi₀ : t 0 = a := rfl
    have hi₁ (j) : IsLeast {u | t j+1 ≤ u ∧ u ∈ times H A ε} (t (j+1)) :=
      least H ha hε (t j+1)
    obtain ⟨hlow,hhigh⟩ := h (t i-a) hT
    rw [show a+(t i-a)=t i by ring] at hlow hhigh
    obtain ⟨cover,pack⟩ := resolved_visit_occupation_bounds _ t a 1 1 zero_lt_one le_rfl hi₀ hi₁ i
    rw [mul_one] at cover pack
    change 1/b^D < (t i-a)/i ∧ (t i-a)/i < 1/l^D
    constructor
    · rw [div_lt_div_iff₀ (pow_pos hb D) hi',one_mul,mul_comm (t i-a)]
      exact pack.trans_lt hhigh
    · rw [div_lt_div_iff₀ hi' (pow_pos hl D),one_mul,mul_comm (t i-a)]
      exact hlow.trans_le cover

/-- The same exponential bases hold for the closed action balls
simultaneously from zero through 2^(K−o(K)). -/
theorem gaussian_records :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      ∀ ε ∈ Ioo (0:ℝ) 2, ∀ l b : ℝ, 0 < l → l < physicalArc ε → physicalArc ε < b →
      ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let H : selfAdjoint (Reg K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ A ∈ Icc 0 (threshold K), ∀ a ∈ Icc (0:ℝ) (32^D*window K),
          (∀ T ≥ record K, l^D*T < volume.real (times H A ε ∩ Icc a (a+T)) ∧
            volume.real (times H A ε ∩ Icc a (a+T)) < b^D*T) ∧
          ∀ i : ℕ, 0 < i → record K ≤ sampled H A ε a i-a →
            1/b^D < (sampled H A ε a i-a)/i ∧ (sampled H A ε a i-a)/i < 1/l^D := by
  filter_upwards [gaussian_separation,gaussian_path_all_prefixes_maximally_projective,
    gaussian_unit_hit_enlargement] with ω hw hi hunit
  intro ε hε l b hl hlx hxb
  obtain ⟨hx,htol⟩ := physicalArc_full hε
  obtain ⟨y,hxy,hyb⟩ := exists_between (lt_min hxb hx.2)
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,hyb.trans_le (min_le_right ..)⟩
  let δ := (zeroGateArcTolerance y-ε)/2
  have hd : 0 < δ := by
    unfold δ
    rw [←htol]
    exact half_pos (sub_pos.mpr (strictMonoOn_zeroGateArcTolerance_full
      ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy))
  have ht := tendsto_add_atTop_nat 3
  filter_upwards [hw,ht.eventually (lower hx hl hlx),
    ht.eventually (upper (subcritical_add_pow_four quota_subcritical) hy (hyb.trans_le (min_le_left ..))),
    ht.eventually (scale_sublinear 50),ht.eventually (small_error hd),hunit _ hd]
    with k hsep hlo hup hs hsmall hpush
  intro K D H A hA a ha
  apply record_bounds H hA.1 hε.1 hl (hx.1.trans hxb)
  intro T hT
  have hT' := (window_le_record K).trans hT
  have hp := (window_pos K).trans_le hT'
  have h₁ := hlo H hsep a ha T hT 0
  have h₂ := hup H (hi k).injective hsep a T hT' _ le_rfl
  rw [visitFraction,add_sub_cancel_left,lt_div_iff₀ hp,htol] at h₁
  rw [visitFraction,add_sub_cancel_left,div_lt_iff₀ hp] at h₂
  refine ⟨h₁.trans_le (measureReal_mono (inter_subset_inter_left _ (scalar_times hA.1))
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)),?_⟩
  apply lt_of_le_of_lt _ h₂
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  apply inter_subset_inter_left
  have hh := hpush (quota K) (ε+δ)
  rw [show ε+δ+δ = zeroGateArcTolerance y by dsimp only [δ]; ring] at hh
  rintro u ⟨v,hv,hfit⟩
  exact hh ⟨v,hv,gate_times (K:=K) (by dsimp only [K]; omega) hs hA.1 hA.2
    (add_le_add_right hsmall ε) hfit⟩

#print axioms gaussian_records

end
end GaloisForLFunctions.HTGeometry.PauliAction
