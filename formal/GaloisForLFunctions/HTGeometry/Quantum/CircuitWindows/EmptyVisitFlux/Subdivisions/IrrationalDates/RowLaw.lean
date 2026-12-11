import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.ConditionalHaar
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.JointRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.HaarRectangles
import GaloisForLFunctions.HTGeometry.PolynomialPhaseAperture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.SpectralTargets.NullBoundary
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation

/-! # Independent circuit readings on a scalar-return excursion -/
open Filter Topology Set MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open PrescribedTimes.JointSpeeds SharpOccupation
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Independent phase rows give independent scalar-entry readings after
one generic dilation. Each row admits its own offset and continuity test. -/
theorem entry_row_pattern {I J L : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype J] [Fintype L]
    (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (g : J→ℝ) (v : L→ℝ)
    (hv : RationallyIndependentFrequency (fun p : L×J => v p.1*g p.2)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ α∉B, ∀ (r : ℝ), 0<r → r<1/2 → ∀ (o : L→ℝ)
      (A : L→Set (UnitAddTorus J)), (∀ j, MeasurableSet (A j)) →
      (∀ j, volume (frontier (A j))=0) →
      Tendsto (fun T : ℝ => (((entryDates E r T).filter (fun t => ∀ j : L,
        finiteClockPhasePoint g (o j+v j*(α*t))∈A j)).card:ℝ)/(entryDates E r T).card)
        atTop (𝓝 (∏ j, volume.real (A j))) := by
  classical
  let f (p : L×J) := v p.1*g p.2
  obtain ⟨B,hB,hs⟩ := entry_dilation_haar E hi f hv
  refine ⟨B,hB,?_⟩
  intro α hα r hr hs' o A hA hfr
  let z (j : L) := finiteClockPhasePoint g (o j)
  obtain ⟨hm,hb,hw⟩ := phaseRectangle_spec A z hA hfr
  have h := hs α hα r hr hs' (phaseRectangle A z) hm hb
  have heq (t : ℝ) : finiteClockPhasePoint f (α*t)∈phaseRectangle A z ↔
      ∀ j, finiteClockPhasePoint g (o j+v j*(α*t))∈A j := by
    change (∀ j, z j+(fun i => finiteClockPhasePoint f (α*t) (j,i))∈A j) ↔ _
    have he (j : L) : z j+(fun i => finiteClockPhasePoint f (α*t) (j,i))=
        finiteClockPhasePoint g (o j+v j*(α*t)) := by
      funext i
      change ((_:ℝ):UnitAddCircle)+((_:ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)
      rw [←AddCircle.coe_add]
      congr 1
      dsimp only [f]
      ring
    simp only [he]
  simpa only [heq,hw] using h

private def primeSpeed (S : Finset Nat.Primes) (j : S) : ℝ := Real.log ((j.val:ℕ):ℝ)

/-- At times o_p+α t log p indexed by distinct primes, the affordable
readings are independent Bernoulli observations over genuine scalar entries. One countable exceptional set suffices for all prefixes, finite
prime sets, offsets, physical errors and gate budgets. -/
theorem gaussian_entry_circuit_patterns :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ B : Set ℝ, B.Countable ∧ ∀ k s : ℕ, ∀ ε : ℝ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∃ p : ℝ, (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
        ∀ α∉B, ∀ η ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ (S : Finset Nat.Primes) (o : S→ℝ) (bits : S→Bool),
          let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => ∀ j : S,
            (o j+Real.log ((j.val:ℕ):ℝ)*(α*t)∈visitSet H s ε ↔ bits j=true))).card:ℝ)/(F T).card)
            atTop (𝓝 (∏ j, if bits j then p else 1-p)) := by
  classical
  have hi (S : Finset Nat.Primes) : RationallyIndependentFrequency (primeSpeed S) :=
    rationallyIndependentFrequency_of_linearIndependent_int
      (GaloisForLFunctions.logPrime_linearIndependent_int.comp Subtype.val Subtype.val_injective)
  have hj := ae_all_iff.mpr (fun S : Finset Nat.Primes => gaussian_joint_phase_rank (primeSpeed S) (hi S))
  filter_upwards [gaussian_path_all_prefixes_maximally_projective,PhaseBoundary.gaussian_uniform_affordable_fraction,hj]
    with ω hs ho hjoint
  let H (k : ℕ) : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
    isSelfAdjoint_pathHamiltonian _⟩
  let e (k : ℕ) := (qubitConfigFin (k+3)).trans (prefixPhaseEnergyEquiv k)
  let E (k : ℕ) := (H k).2.isHermitian.eigenvalues ∘ (e k).symm
  let f (k : ℕ) := RHTower.zeroProjectiveFrequency (E k)
  choose C hC hc using fun (k : ℕ) (S : Finset Nat.Primes) => entry_row_pattern
    (fun l => -(H k).2.isHermitian.eigenvalues l) (maximallyProjectiveEnergy_neg (hs k))
    (f k) (primeSpeed S) (hjoint S k)
  refine ⟨⋃ k, ⋃ S, C k S,countable_iUnion fun k => countable_iUnion (hC k),?_⟩
  intro k s ε K Hk E0
  let A := projectiveContinuousCircuitCaptureTarget (e k) (hermitianEigenbasisUnitary (H k).2.isHermitian) s ε
  have hA : IsClosed A := isClosed_projectiveContinuousCircuitCaptureTarget ..
  have hf : volume (frontier A)=0 := PhaseBoundary.spectral_target_null (e k) _ (E k) ((hs k).comp_equiv (e k).symm) s ε
  have hmem (t : ℝ) : finiteClockPhasePoint (f k) t∈A ↔ t∈visitSet (H k) s ε :=
    (physical_circuit_approximation_iff_spectral_capture (e k) (H k) s ε t).symm
  refine ⟨volume.real A,ho k s ε,?_⟩
  intro α hα η hη S o bits F
  have hx := (physicalArc_spec hη.1 hη.2).1
  let U (j : S) := if bits j then A else Aᶜ
  have um (j : S) : MeasurableSet (U j) := by
    cases hj : bits j <;> simp only [U,hj,Bool.false_eq_true,if_false,if_true] <;>
      first | exact hA.measurableSet | exact hA.measurableSet.compl
  have uf (j : S) : volume (frontier (U j))=0 := by
    cases hj : bits j <;> simpa only [U,hj,Bool.false_eq_true,if_false,if_true,frontier_compl] using hf
  have h := hc k S α (fun h => hα (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨S,h⟩⟩))
    _ hx.1 hx.2 o U um uf
  have hm : volume.real Aᶜ=1-volume.real A := by rw [measureReal_compl hA.measurableSet,probReal_univ]
  have mass (j : S) : volume.real (U j)=(if bits j then volume.real A else 1-volume.real A) := by
    cases hj : bits j <;> simp [U,hj,hm]
  have fit (j : S) (t : ℝ) : finiteClockPhasePoint (f k) t∈U j ↔
      (t∈visitSet (H k) s ε ↔ bits j=true) := by
    cases hj : bits j <;> simp [U,hj,hmem t]
  simp only [mass] at h
  apply h.congr
  intro T
  apply congrArg (fun G : Finset ℝ => (G.card:ℝ)/(F T).card)
  ext t
  simp only [Finset.mem_filter,fit,primeSpeed,F,Hk,E0,H,K]

/-- At times o_p+α t log p indexed by distinct primes, the first
affordable reading has geometric survival probabilities over genuine scalar
entries t. One countable exceptional set suffices for all prefixes, finite
prime sets, offsets, physical errors and gate budgets. -/
theorem gaussian_entry_geometric_survival :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ B : Set ℝ, B.Countable ∧ ∀ k s : ℕ, ∀ ε : ℝ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∃ p : ℝ, (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
        ∀ α∉B, ∀ η ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ (S : Finset Nat.Primes) (o : S→ℝ),
          let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => ∀ j : S,
            o j+Real.log ((j.val:ℕ):ℝ)*(α*t)∉visitSet H s ε)).card:ℝ)/(F T).card)
            atTop (𝓝 ((1-p)^S.card)) := by
  filter_upwards [gaussian_entry_circuit_patterns] with ω hh
  obtain ⟨B,hB,hw⟩ := hh
  refine ⟨B,hB,?_⟩
  intro k s ε K H E
  obtain ⟨p,hp,hl⟩ := hw k s ε
  refine ⟨p,hp,?_⟩
  intro α hα η hη S o F
  simpa only [Bool.false_eq_true,iff_false,if_false,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
    using hl α hα η hη S o (fun _ => false)

#print axioms gaussian_entry_circuit_patterns
#print axioms gaussian_entry_geometric_survival
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
