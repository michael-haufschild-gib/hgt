import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.Reconstruction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.CrossingRecords
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.HighPrecision.ScalarWindows
import GaloisForLFunctions.HTGeometry.ThermodynamicSameFieldUHFRecurrenceComplexityLaw

/-! # Recurrence meshes for true scalar entries of one frozen chain -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- Unit separation moves a scalar visit to a genuine entry at most one
unit earlier, uniformly for all sufficiently small scalar precisions. -/
private theorem entry_gap {K : ℕ} (H : selfAdjoint (Register K)) {η B : ℝ} (hη : 0<η)
    (hs : ∀ v ∈ visitSet H 0 η, v+1 ∉ visitSet H 0 η)
    (hit : ∀ a : ℝ, ∃ t ∈ Icc a (a+B), t∈visitSet H 0 η) (a : ℝ) :
    ∃ t ∈ Icc a (a+(1+B)), Entry (visitSet H 0 η) t := by
  obtain ⟨v,hv,hfit⟩ := hit (a+1)
  have hout : v-1 ∉ visitSet H 0 η := fun h => hs _ h (by simpa only [sub_add_cancel] using hfit)
  let t := PrecisionReturns.firstVisit H (v-1) 0 η
  have hf := PrecisionReturns.firstVisit_isLeast H (v-1) 0 hη
  have hlo : v-1<t := lt_of_le_of_ne hf.1.1 (fun hh => hout (hh ▸ hf.1.2))
  have hup : t≤v := hf.2 ⟨by linarith only,hfit⟩
  refine ⟨t,⟨by linarith only [hv.1,hlo],by linarith only [hv.2,hup]⟩,
    hf.1.2,t-(v-1),sub_pos.mpr hlo,?_⟩
  intro z hz hh
  exact hz.2.not_ge (hf.2 ⟨by linarith only [hz.1],hh⟩)

/-- On large prefixes each small positive tolerance has a finite entry gap.
At precision 2^(-D) a deterministic doubly exponential gap works. -/
theorem gaussian_entry_meshes :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      (∀ η ∈ Ioc (0:ℝ) (1/10), ∃ G > (0:ℝ), ∀ a : ℝ,
        ∃ t ∈ Icc a (a+G), Entry (visitSet H 0 η) t) ∧
      ∀ a : ℝ, ∃ t ∈ Icc a (a+(1+(2:ℝ)^(D^q))), Entry (visitSet H 0 (1/(2:ℝ)^D)) t := by
  obtain ⟨q,hh⟩ := SpectralJets.HighPrecision.gaussian_fine_scalar_windows
  refine ⟨q,?_⟩
  filter_upwards [hh,eventual_unit_separation,gaussian_path_all_prefixes_maximally_projective]
    with ω hf hu hspec
  filter_upwards [hf,(tendsto_add_atTop_nat 1).eventually hu] with k hf hu
  intro K D H
  have hd : 0<D := Nat.two_pow_pos K
  let e : (Fin K → Bool) ≃ Fin ((D-1)+1) := (Fintype.equivFin _).trans
    (finCongr (by simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; dsimp only [D] at *; omega))
  constructor
  · intro η hη
    obtain ⟨B,hB,hrep⟩ := maximallyProjective_unitaryEvolution_projectiveReturn_syndetic
      e H.2.isHermitian ((hspec k).comp_equiv e.symm) hη.1
    refine ⟨1+B,by linarith only [hB],entry_gap H hη.1 (hu η hη).1 ?_⟩
    intro a
    obtain ⟨v,hv,z,hz,hfit⟩ := hrep a
    exact ⟨v,hv,z,hz,TwoQubitCircuit.one K,by rfl,by rw [TwoQubitCircuit.one_eval]; exact hfit.le⟩
  · have hD : 4≤D := (show 4=(2:ℕ)^2 by decide) ▸
      Nat.pow_le_pow_right (by decide) (show 2≤K by dsimp only [K]; omega)
    have htol : 1/(2:ℝ)^D ≤ 1/10 := one_div_le_one_div_of_le (by norm_num)
      ((show (10:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hD))
    exact entry_gap H (by positivity) (hu _ ⟨by positivity,htol⟩).1 hf

/-- A finite physical error bound, valid for all starts, all widths and all
budgets on the same prefix and with a deterministic observation threshold. -/
theorem gaussian_fine_detuned_minimum :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let η := 1/(2:ℝ)^D
      let G := 1+(2:ℝ)^(D^q)
      ∀ T ≥ G, ∀ (a L : ℝ), 0≤L →
        (∀ v ∈ Icc a (a+L), ∃ t ∈ samples H η T, ∀ s : ℕ,
          |orbitCircuitDistance H s (detuned a L T t)-orbitCircuitDistance H s v| ≤ η+meshError H L G T) ∧
        ∀ s : ℕ, sampleMinimum H s η a L T ∈ Icc (windowMinimum H s a L-η)
          (windowMinimum H s a L+η+meshError H L G T) := by
  obtain ⟨q,hw⟩ := gaussian_entry_meshes
  refine ⟨q,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with k hk
  intro K D H η G T hT a L hL
  have hp : 0<G := by dsimp only [G]; positivity
  exact ⟨recover_date H hp hk.2 hT a L hL,minimum_bounds H hp hk.2 hT a L hL⟩

#print axioms gaussian_entry_meshes
#print axioms gaussian_fine_detuned_minimum
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
