import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.SelectedEnergy
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.NeighbourMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.DateTail

/-! # A physical circuit test split by the two measured boundary energies -/

open Real MeasureTheory Finset Set
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

private theorem prefix_cover {n : ℕ} (S G J Z : Set (PathLabel n→ℝ))
    (hS : MeasurableSet S) (hJ : MeasurableSet J) (hz : Z⊆(S∪G)∪J) :
    let f := fun (ω : PathPauliDisorder) => (pathPauliDisorderShell ω n).ofLp
    let μ := Measure.pi fun _ : PathLabel n => ProbabilityTheory.gaussianReal 0 1
    pathPauliDisorderLaw.real (f ⁻¹' Z)≤μ.real S+pathPauliDisorderLaw.real (f ⁻¹' G)+μ.real J := by
  intro f μ
  have h₁ : pathPauliDisorderLaw.real (f ⁻¹' S)=μ.real S :=
    (prefix_measure n).measureReal_preimage hS.nullMeasurableSet
  have h₂ : pathPauliDisorderLaw.real (f ⁻¹' J)=μ.real J :=
    (prefix_measure n).measureReal_preimage hJ.nullMeasurableSet
  have hu : f ⁻¹' Z⊆(f ⁻¹' S∪f ⁻¹' G)∪f ⁻¹' J := preimage_mono hz
  apply (measureReal_mono (μ:=pathPauliDisorderLaw) hu (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((measureReal_union_le _ _).trans_eq (congrArg (· + _) h₁)) h₂.le

/-- On the bulk event, a circuit fit either passes the adaptive packet
test or exceeds one of the two Gaussian energy bounds. -/
theorem bulk_fit_mass {n N : ℕ} (hN : 0<N) (s : ℕ) (e t F E R : ℝ)
    {w : ℝ} (hw : 0≤w) :
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    let μ := Measure.pi fun _ : PathLabel n => ProbabilityTheory.gaussianReal 0 1
    let f := fun (ω : PathPauliDisorder) => (pathPauliDisorderShell ω n).ofLp
    let q := (n+1)/(3*N)
    let B := 18*q*w^2
    let T y := cutLabels (bufferedOwner (n:=n) hN y)
    let L := bondLabels (n:=n) hN
    let V := affordableDraw n s e t
    let M := μ.real {z | z∈V ∩ seamEnergyBounds (T (owners L z)) F E B R}
    w*sqrt (sqrt (q:ℝ))≤1 →
      pathPauliDisorderLaw.real (f ⁻¹' (V∩drawBounds ∅ F E 0)) ≤ M+
        (2:ℝ)^q*exp (-((q:ℝ)*N*(2*gaussianDensityFloor*w)^9))+
        (sqrt 2)^(387*q)/exp (R/4) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  intro μ f q B T L V M hmax
  let S : Set (PathLabel n→ℝ) := {z | z∈V∩seamEnergyBounds (T (owners L z)) F E B R}
  let G : Set (PathLabel n→ℝ) := {z | B<energyOn (T (owners L z)) z}
  let J : Set (PathLabel n→ℝ) := {z | R≤energyOn (seamNeighbourhood (T (owners L z))\T (owners L z)) z}
  have hS : MeasurableSet S := measurable_owned_test (n:=n) hN
    (fun y => V∩seamEnergyBounds (T y) F E B R) fun y =>
    (measurable_affordableDraw n s e t).inter ((measurable_drawBounds (T y) F E B).inter
      (measurable_drawBounds (seamNeighbourhood (T y)\T y) F E R))
  have hJ : MeasurableSet J := measurable_owned_test (n:=n) hN
    (fun y => {z | R≤energyOn (seamNeighbourhood (T y)\T y) z}) fun _ =>
      measurableSet_le measurable_const (by unfold energyOn; fun_prop)
  have hsub : V∩drawBounds ∅ F E 0⊆(S∪G)∪J := by
    rintro z ⟨hfit,hm⟩
    by_cases hg : z∈G
    · exact Or.inl (Or.inr hg)
    by_cases hj : z∈J
    · exact Or.inr hj
    have hb : energyOn (T (owners L z)) z≤B := le_of_not_gt hg
    have he : energyOn (seamNeighbourhood (T (owners L z))\T (owners L z)) z<R :=
      lt_of_not_ge hj
    exact Or.inl (Or.inl ⟨hfit,⟨hm.1,hb⟩,hm.1,he.le⟩)
  apply (prefix_cover S G J (V∩drawBounds ∅ F E 0) hS hJ hsub).trans
  exact add_le_add (add_le_add (le_refl M) (selected_seam_energy_tail (n:=n) hN hw hmax))
    (neighbour_energy_tail (n:=n) hN R)

#print axioms bulk_fit_mass
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
