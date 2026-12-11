import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.Clock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.PhysicalMesh

/-! # Recovering the physical first visit from nearly resonant entry clocks -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- At every origin and budget, the first marked scalar entry, compressed
by its detuning, recovers the original elapsed first wait. At entry error η
the mark is read at error e+2η; this also recovers tangential contacts. -/
theorem gaussian_first_detuned_reading :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ (a : ℝ) (s : ℕ), ∀ e > (0:ℝ), ∀ h > (0:ℝ), ∃ c > (0:ℝ),
        ∀ η ∈ Ioo (0:ℝ) c, ∃ b > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) b,
          let S := markedTimes H a s η (e+2*η) δ
          IsLeast S (sInf S) ∧ |δ*sInf S-(PrecisionReturns.firstVisit H a s e-a)|<h := by
  obtain ⟨_,hmesh⟩ := gaussian_entry_meshes
  filter_upwards [hmesh,eventual_unit_separation] with ω hmesh hsep
  filter_upwards [hmesh,(tendsto_add_atTop_nat 1).eventually hsep] with k hm hs
  intro K H a s e he h hh
  obtain ⟨κ,hκ,hbefore⟩ := first_visit_right_clearance H a s he hh
  refine ⟨min (κ/3) (1/10),lt_min (by positivity) (by norm_num),?_⟩
  intro η hη
  have heps : η ∈ Ioc (0:ℝ) (1/10) := ⟨hη.1,(hη.2.trans_le (min_le_right ..)).le⟩
  obtain ⟨G,hG,hgaps⟩ := hm.1 η heps
  let W := circuitHamiltonianSpectralWidth H/2
  have hW : 0≤W := div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) zero_le_two
  have hden : 0<1+W := by linarith only [hW]
  refine ⟨min h (η/(1+W))/G,div_pos (lt_min hh (div_pos hη.1 hden)) hG,?_⟩
  intro δ hδ S
  have hsize := (lt_div_iff₀ hG).mp hδ.2
  have hm₁ : δ*G<h := hsize.trans_le (min_le_left ..)
  have hm₂ := (lt_div_iff₀ hden).mp (hsize.trans_le (min_le_right ..))
  have hg : W*(δ*G) ≤ η := by
    linarith only [show 0≤δ*G from mul_nonneg hδ.1.le hG.le,hm₂]
  obtain ⟨hmin,hl,hu⟩ := first_marked_bounds H hη.1 he hδ.1 hgaps
    (fun t ht u hu => (hs η heps).2 t ht.1 u hu) hg a s
  have he' : e+3*η ∈ Icc e (e+κ) := ⟨by linarith only [hη.1],by
    linarith only [hη.2.trans_le (min_le_left (κ/3) (1/10))]⟩
  exact ⟨hmin,abs_lt.mpr ⟨by linarith only [hbefore _ he',hl],by linarith only [hu,hm₁]⟩⟩

#print axioms gaussian_first_detuned_reading
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
