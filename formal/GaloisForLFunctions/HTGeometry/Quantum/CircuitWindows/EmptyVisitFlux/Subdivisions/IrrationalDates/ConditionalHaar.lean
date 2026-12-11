import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.PinnedTests

/-! # Haar phase readings conditional on a genuine scalar entry -/
open Filter Topology MeasureTheory Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open AdaptiveSampling
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- For a prescribed closing pair, count entries whose dilated dates
hit a phase test. Their rate is the original closing flux times Haar mass. -/
theorem pair_dilation_rate (E : I → ℝ) (hi : MaximallyProjectiveEnergy E) (i j : I)
    (g : J → ℝ) (hg : RationallyIndependentFrequency g) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ α∉B, ∀ (r : Icc (0:ℝ) (1/2)) (Y : Set (J → UnitAddCircle)),
      MeasurableSet Y → volume (frontier Y)=0 →
      Tendsto (fun T : ℝ => (((markedDates E i j r (forwardUnitArc r) T).filter
        (fun t => finiteClockPhasePoint g (α*t)∈Y)).card:ℝ)/T) atTop
        (𝓝 (volume.real Y*((r:ℝ)^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi))))) := by
  classical
  by_cases he : E j<E i
  swap
  · refine ⟨∅,countable_empty,?_⟩
    intro α _ r Y _ _
    simp [markedDates,he,max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  let U := {l : I // l≠i}
  let b : U := ⟨j,fun eq => he.ne (congrArg E eq)⟩
  let L := {l : U // l≠b}
  let ω := projectiveFrequency E i
  let f (l : L) := ω l.val
  let τ := 2*Real.pi/(E i-E j)
  have ht : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  have hpin : τ*ω b=((-1:ℤ):ℝ)*(2*Real.pi) := by
    change 2*Real.pi/(E i-E j)*(E j-E i)=_
    push_cast; field_simp [(sub_pos.mpr he).ne']; ring
  have hfree := free_when_pinned ω (maximallyProjectiveEnergy_projectiveFrequency_independent E hi i)
    b ht.ne' (-1) hpin
  refine ⟨exceptionalDilations f g τ,countable_exceptionalDilations ..,?_⟩
  intro α hα r Y hY hy
  exact pair_test_rate E i j g α (fun _ => joint_free ht.ne' hfree hg hα) r Y hY hy

/-- Removing duplicate closing labels gives the same conditional law on
the full set of distinct genuine positive scalar entries. -/
theorem entry_dilation_haar [Nontrivial I] (E : I → ℝ) (hi : MaximallyProjectiveEnergy E)
    (g : J → ℝ) (hg : RationallyIndependentFrequency g) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ α∉B, ∀ (r : ℝ), 0<r → r<1/2 →
      ∀ Y : Set (J → UnitAddCircle), MeasurableSet Y → volume (frontier Y)=0 →
      Tendsto (fun T : ℝ => (((entryDates E r T).filter (fun t => finiteClockPhasePoint g (α*t)∈Y)).card:ℝ)/
        ((entryDates E r T).card:ℝ)) atTop (𝓝 (volume.real Y)) := by
  classical
  choose B hB hl using fun p : I×I => pair_dilation_rate E hi p.1 p.2 g hg
  refine ⟨⋃ p, B p,countable_iUnion hB,?_⟩
  intro α hα r hr hs Y hY hy
  let R : Icc (0:ℝ) (1/2) := ⟨r,hr.le,hs.le⟩
  exact entry_test_fraction E hi r (volume.real Y) hr hs _ (fun p =>
    hl p α (fun h => hα (mem_iUnion.mpr ⟨p,h⟩)) R Y hY hy)

#print axioms pair_dilation_rate
#print axioms entry_dilation_haar
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
