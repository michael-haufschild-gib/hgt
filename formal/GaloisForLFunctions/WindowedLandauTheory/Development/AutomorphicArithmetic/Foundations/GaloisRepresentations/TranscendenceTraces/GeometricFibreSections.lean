import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricPointAmalgamation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! Finite schemes over a field are discrete.
Each point gives a unique geometric lift over a fixed extension
of the base field. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace GlobalTheory.FinEt

open UpperTheory.Gal.TranscendenceTraces

theorem discreteTopology_of_finite_field {Ω : Type} [Field Ω] {V : Scheme.{0}}
    (r : V ⟶ gp Ω) [IsFinite r] : DiscreteTopology V := by
  letI : IsAffine V := isAffine_of_isAffineHom r
  let e := V.isoSpec
  let a := Spec.preimage (e.inv ≫ r)
  have ha : Spec.map a = e.inv ≫ r := Spec.map_preimage _
  letI : IsFinite (Spec.map a) := ha.symm ▸ inferInstanceAs (IsFinite (e.inv ≫ r))
  letI : Algebra Ω Γ(V, ⊤) := a.hom.toAlgebra
  letI : Module.Finite Ω Γ(V, ⊤) := (IsFinite.SpecMap_iff a).mp inferInstance
  letI : IsArtinianRing Γ(V, ⊤) := IsArtinianRing.of_finite Ω _
  letI : DiscreteTopology ↥(Spec Γ(V, ⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(V, ⊤)))
  exact (Scheme.homeoOfIso e).isEmbedding.discreteTopology

theorem geometric_sections_bijOn_points {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {V : Scheme.{0}} (r : V ⟶ gp Ω) [IsFinite r] :
    Set.BijOn (fun z : gp Ω ⟶ V => pt z) {z | z ≫ r = 𝟙 _} Set.univ := by
  letI := discreteTopology_of_finite_field r
  refine ⟨fun _ _ => Set.mem_univ _, fun z hz z' hz' hp => ?_, fun x _ => ?_⟩
  · exact ext_of_apply_closedPoint_eq r hz hz' hp
  · have hx : IsClosed {x} := isClosed_discrete _
    exact ⟨pointOfClosedPoint r x hx, pointOfClosedPoint_comp r x hx,
      pointOfClosedPoint_apply r x hx _⟩

/-- Over an algebraically closed field, a point and the base
geometric morphism determine a lift through a finite morphism. -/
theorem geometric_fibrePoint_injective {Ω L : Type} [Field Ω] [IsAlgClosed Ω] [Field L]
    {V : Scheme.{0}} (r : V ⟶ gp Ω) [IsFinite r] (a : gp L ⟶ gp Ω) :
    Set.InjOn (fun z : gp L ⟶ V => pt z) (fib r a) := by
  intro z hz z' hz' hp
  letI := discreteTopology_of_finite_field r
  let x := pt z
  have hx : IsClosed {x} := isClosed_discrete _
  let e := residueFieldIsoBase r x hx
  obtain ⟨φ, hφ⟩ := geometricPoint_factor_residue z (x := x) rfl
  obtain ⟨φ', hφ'⟩ := geometricPoint_factor_residue z' (x := x) hp.symm
  have hcomp : Spec.map φ ≫ Spec.map e.inv = Spec.map φ' ≫ Spec.map e.inv := by
    rw [show Spec.map e.inv = V.fromSpecResidueField x ≫ r from SpecMap_residueFieldIsoBase_inv r x hx,
      ← Category.assoc, ← Category.assoc, ← hφ, ← hφ']
    exact (show z ≫ r = a from hz).trans (show z' ≫ r = a from hz').symm
  rw [hφ, hφ', (cancel_mono (Spec.map e.inv)).mp hcomp]

end GlobalTheory.FinEt

#print axioms GlobalTheory.FinEt.geometric_sections_bijOn_points
#print axioms GlobalTheory.FinEt.geometric_fibrePoint_injective
