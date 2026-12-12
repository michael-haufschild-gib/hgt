import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Lower
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Upper
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Deadline

/-! # The occupation and spacing exponents on the original clock -/

open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open SharpOccupation SharpOccupation.FiniteRecords

/-- Uniform upper bounds on all translated records, and matching
lower bounds for every record starting in the early interval.
The interval includes the original crossing and every first fit. -/
theorem gaussian_occupation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ s : ℕ → ℕ, subcriticalBudget s →
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ l b : ℝ, 0 < l → l < x → x < b →
      ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let H : selfAdjoint (SharpOccupation.Register K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ j ≤ s K,
          (∀ a T, window K ≤ T → visitFraction H j (zeroGateArcTolerance x) a (a+T) < b^D) ∧
          ∀ a ∈ Icc (0:ℝ) (32^D*window K), ∀ T ≥ record K,
            l^D < visitFraction H j (zeroGateArcTolerance x) a (a+T) := by
  filter_upwards [gaussian_separation,gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  intro s h x hx l b hl hlx hxb
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually (lower hx hl hlx),
    (tendsto_add_atTop_nat 3).eventually (upper h hx hxb)] with k hk hlo hup
  intro K D H j hj
  exact ⟨fun a T ht => hup H (hs k).injective hk a T ht j hj,
    fun a ha T ht => hlo H hk a ha T ht j⟩

/-- At physical tolerance ε the two exponential bases are x and 1/x
for affordable fraction and resolved mean spacing respectively.
The observation cutoff is uniform in ε and in the subcritical budget. -/
theorem gaussian_record_rates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ s : ℕ → ℕ, subcriticalBudget s →
      ∀ ε ∈ Ioo (0:ℝ) 2, ∀ l b : ℝ, 0 < l → l < physicalArc ε → physicalArc ε < b →
      ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let H : selfAdjoint (SharpOccupation.Register K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ j ≤ s K, ∀ a ∈ Icc (0:ℝ) (32^D*window K),
          (∀ T ≥ record K, l^D < visitFraction H j ε a (a+T) ∧
            visitFraction H j ε a (a+T) < b^D) ∧
          ∃ t, records H j ε a t ∧ ∀ i : ℕ, 0 < i → record K ≤ t i-a →
            1/b^D < (t i-a)/i ∧ (t i-a)/i < 1/l^D := by
  filter_upwards [gaussian_occupation,gaussian_unit_hit_enlargement] with ω hocc hunit
  intro s hs ε hε l b hl hlx hxb
  let x := physicalArc ε
  obtain ⟨hx,htol⟩ := physicalArc_full hε
  obtain ⟨y,hxy,hyb⟩ := exists_between (lt_min hxb hx.2)
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,hyb.trans_le (min_le_right ..)⟩
  have hδ : 0 < zeroGateArcTolerance y-ε := by
    rw [←htol]
    exact sub_pos.mpr (strictMonoOn_zeroGateArcTolerance_full ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy)
  filter_upwards [hocc s hs x hx l b hl hlx hxb,
    hocc (fun n => s n+n^4) (subcritical_add_pow_four hs) y hy l b hl (hlx.trans hxy)
      (hyb.trans_le (min_le_left ..)),hunit _ hδ] with k hlow hhigh hw
  intro K D H j hj a ha
  have hobs (T : ℝ) (hT : record K ≤ T) :
      l^D < visitFraction H j ε a (a+T) ∧ visitFraction H j ε a (a+T) < b^D := by
    rw [←htol]
    exact ⟨(hlow j hj).2 a ha T hT,(hlow j hj).1 a T ((window_le_record K).trans hT)⟩
  refine ⟨hobs,?_⟩
  let t (i : ℕ) : ℝ := Nat.rec a (fun _ v => PrecisionReturns.firstVisit H (v+1) j ε) i
  have ht : records H j ε a t := ⟨rfl,fun i => PrecisionReturns.firstVisit_isLeast H (t i+1) j hε.1⟩
  refine ⟨t,ht,fun i hi htime => ?_⟩
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hrecord := (window_le_record K).trans htime
  have hpos := (window_pos K).trans_le hrecord
  have hsmall := (hobs _ htime).1
  have hlarge := (hhigh (j+K^4) (Nat.add_le_add_right hj _)).1 a (t i-a) hrecord
  rw [show a+(t i-a)=t i by ring] at hsmall hlarge
  have henlarge := hw j ε
  rw [show ε+(zeroGateArcTolerance y-ε)=zeroGateArcTolerance y by ring] at henlarge
  obtain ⟨cover,pack⟩ := resolved_visit_occupation_bounds _ t a 1 1 zero_lt_one le_rfl ht.1 ht.2 i
  rw [mul_one] at cover pack
  have hpack := pack.trans (measureReal_mono (inter_subset_inter_left _ henlarge)
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne))
  have hupper := (div_lt_iff₀ hpos).mp hlarge
  have hlower := (lt_div_iff₀ hpos).mp hsmall
  constructor
  · rw [div_lt_div_iff₀ (pow_pos (hx.1.trans hxb) D) hi',one_mul,mul_comm (t i-a)]
    exact hpack.trans_lt hupper
  · rw [div_lt_div_iff₀ hi' (pow_pos hl D),one_mul]
    simpa only [mul_comm (t i-a)] using hlower.trans_le cover

#print axioms gaussian_record_rates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
