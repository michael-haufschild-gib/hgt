import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.Prescribed.ClosingRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.JointRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.HaarRectangles
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.SpectralTargets.NullBoundary
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation

/-! # Prescribed incommensurate readings of one return excursion -/
open Filter Topology Set MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open PrescribedTimes.JointSpeeds SharpOccupation
noncomputable section

/-- Adjoin the observation at the scalar-entry date itself. -/
def withUnitSpeed {I : Type*} (v : I→ℝ) : Option I→ℝ
  | none => 1
  | some j => v j

private theorem split_rank {I J : Type} [Fintype I] [Fintype J] (v : I→ℝ) (f : J→ℝ)
    (hi : RationallyIndependentFrequency (fun p : Option I×J => withUnitSpeed v p.1 * f p.2)) :
    RationallyIndependentFrequency (Sum.elim f (fun p : I×J => v p.1*f p.2)) := by
  intro m hm
  let n (p : Option I×J) := match p.1 with
    | none => m (.inl p.2)
    | some i => m (.inr (i,p.2))
  have h : finiteTorusCharacterDetuning n (fun p : Option I×J => withUnitSpeed v p.1*f p.2)=0 := by
    simpa [finiteTorusCharacterDetuning,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_option,
      n,withUnitSpeed,add_comm] using hm
  have hz := hi n h
  funext p
  cases p with
  | inl j => exact congrFun hz (none,j)
  | inr p => exact congrFun hz (some p.1,p.2)

/-- Joint rank with the unit-speed row transfers Haar measure to every
genuine entry, with each speed fixed before observing the disorder. -/
theorem gaussian_prescribed_entry_patterns {L : Type} [Fintype L] (v : L→ℝ)
    (hv : RationallyIndependentFrequency (withUnitSpeed v)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k s : ℕ, ∀ ε : ℝ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∃ p : ℝ, (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
        ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), ∀ (o : L→ℝ) (bits : L→Bool),
          let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => ∀ j,
            (o j+v j*t∈visitSet H s ε ↔ bits j=true))).card:ℝ)/(F T).card) atTop
            (𝓝 (∏ j, if bits j then p else 1-p)) := by
  classical
  filter_upwards [gaussian_path_all_prefixes_maximally_projective,PhaseBoundary.gaussian_uniform_affordable_fraction,
    gaussian_joint_phase_rank (withUnitSpeed v) hv] with ω hspec ho hrank k s ε
  intro K H E
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let E₀ := H.2.isHermitian.eigenvalues ∘ e.symm
  let f := RHTower.zeroProjectiveFrequency E₀
  let g (p : L×Fin (2^K-1)) := v p.1*f p.2
  have hr := split_rank v f (hrank k)
  have hmax : MaximallyProjectiveEnergy E₀ := (hspec k).comp_equiv e.symm
  have hE : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_neg (hspec k)
  let A := projectiveContinuousCircuitCaptureTarget e (hermitianEigenbasisUnitary H.2.isHermitian) s ε
  have hA : IsClosed A := isClosed_projectiveContinuousCircuitCaptureTarget ..
  have hb : volume (frontier A)=0 := PhaseBoundary.spectral_target_null e _ E₀ hmax s ε
  have hmem (t : ℝ) : finiteClockPhasePoint f t∈A ↔ t∈visitSet H s ε :=
    (physical_circuit_approximation_iff_spectral_capture e H s ε t).symm
  refine ⟨volume.real A,ho k s ε,?_⟩
  intro η hη o bits F
  let r := physicalArc η
  have hx := (physicalArc_spec hη.1 hη.2).1
  let R : Icc (0:ℝ) (1/2) := ⟨r,hx.1.le,hx.2.le⟩
  let U (j : L) := if bits j then A else Aᶜ
  let z (j : L) := finiteClockPhasePoint f (o j)
  have um (j : L) : MeasurableSet (U j) := by
    cases hj : bits j <;> simp only [U,hj,Bool.false_eq_true,if_false,if_true] <;>
      first | exact hA.measurableSet | exact hA.measurableSet.compl
  have uf (j : L) : volume (frontier (U j))=0 := by
    cases hj : bits j <;> simpa only [U,hj,Bool.false_eq_true,if_false,if_true,frontier_compl] using hb
  let Y := phaseRectangle U z
  obtain ⟨hY,hy,hmass⟩ := phaseRectangle_spec U z um uf
  have hfree (i j : Fin K→Bool) (he : E j<E i) :
      AdaptiveSampling.FreeAtStep (Sum.elim (fun l : FaceLevels i j (fun h => he.ne (congrArg E h)) =>
        projectiveFrequency E i l.val) (fun l => 1*g l)) (2*Real.pi/(E i-E j)) := by
    have hrel : (RHTower.zeroProjectiveFrequency (fun a => -E (e.symm a)))=f := by
      funext a
      simp only [E,E₀,f,RHTower.zeroProjectiveFrequency,neg_neg,Function.comp_apply]
    have hj : RationallyIndependentFrequency (Sum.elim (RHTower.zeroProjectiveFrequency (fun a => -E (e.symm a))) g) := by
      rw [hrel]
      exact hr
    simpa only [one_mul] using pair_step_free_of_joint E hE e g hj i j he
  let test (t : ℝ) := finiteClockPhasePoint g (1*t)∈Y
  have h := entry_test_fraction E hE r (volume.real Y) hx.1 hx.2 test (fun p =>
    pair_test_rate E p.1 p.2 g 1 (hfree p.1 p.2) R Y hY hy)
  have hcom : volume.real Aᶜ=1-volume.real A := by
    rw [measureReal_compl hA.measurableSet,probReal_univ]
  have mass (j : L) : volume.real (U j)=(if bits j then volume.real A else 1-volume.real A) := by
    cases hj : bits j <;> simp [U,hj,hcom]
  have heq (t : ℝ) : test t ↔ ∀ j, (o j+v j*t∈visitSet H s ε ↔ bits j=true) := by
    change (∀ j, z j+(fun i => finiteClockPhasePoint g (1*t) (j,i))∈U j) ↔ _
    have add (j : L) : z j+(fun i => finiteClockPhasePoint g (1*t) (j,i))=finiteClockPhasePoint f (o j+v j*t) := by
      funext i
      change ((_:ℝ):UnitAddCircle)+((_:ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)
      rw [←AddCircle.coe_add]
      congr 1
      dsimp only [g]
      ring
    apply forall_congr'
    intro j
    rw [add]
    cases hj : bits j <;> simp [U,hj,hmem]
  rw [show volume.real Y=∏ j, (if bits j then volume.real A else 1-volume.real A) by
    simpa only [mass] using hmass] at h
  apply h.congr
  intro T
  apply congrArg (fun S : Finset ℝ => (S.card:ℝ)/(F T).card)
  ext t
  simp only [Finset.mem_filter,heq,F,r]

#print axioms gaussian_prescribed_entry_patterns
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
