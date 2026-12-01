import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricFibreSections
import Mathlib.RingTheory.Etale.QuasiFinite

/-! After an étale change of base, an idempotent cuts out a clopen
component containing exactly one point of the selected finite fibre. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.FinEt
open scoped TensorProduct

namespace UpperTheory.Gal.TranscendenceTraces

private theorem isolate_spec_fibre_point (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (z : Spec (CommRingCat.of B)) :
    ∃ (A : Sq (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (W : Set A.V) (v : A.V),
      Etale A.u ∧ IsClopen W ∧ v ∈ W ∧ A.v v = z ∧
        ∀ w ∈ W, A.r w = A.r v → w = v := by
  let z' : PrimeSpectrum B := z
  haveI : z'.asIdeal.IsPrime := z'.isPrime
  haveI : Algebra.QuasiFiniteAt R z'.asIdeal := inferInstance
  obtain ⟨R', _, _, hEt, P, _, _, e, he, P', hP', hlo, hq, heP, -, -, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (z'.asIdeal.under R) z'.asIdeal
  have pb := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R R' B)).flip
  refine ⟨⟨Spec (CommRingCat.of R'), Spec (CommRingCat.of (TensorProduct R R' B)), _, _, _, pb⟩,
    ((PrimeSpectrum.basicOpen e : TopologicalSpace.Opens (PrimeSpectrum (TensorProduct R R' B))) :
      Set (PrimeSpectrum (TensorProduct R R' B))),
    (⟨P', hP'⟩ : PrimeSpectrum (TensorProduct R R' B)), ?_, ?_, ?_, ?_, ?_⟩
  · exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hEt)
  · exact PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  · exact heP
  · apply PrimeSpectrum.ext
    exact hq
  · intro v' hv' hr
    have h1 : (v' : PrimeSpectrum (TensorProduct R R' B)).asIdeal.LiesOver P := by
      constructor
      have h2 : Ideal.comap (algebraMap R' (TensorProduct R R' B))
          (v' : PrimeSpectrum (TensorProduct R R' B)).asIdeal =
          Ideal.comap (algebraMap R' (TensorProduct R R' B)) P' :=
        congrArg PrimeSpectrum.asIdeal hr
      rw [Ideal.under, h2]
      exact hlo.over
    apply PrimeSpectrum.ext
    exact huniq _ (PrimeSpectrum.isPrime _) h1 hv'

theorem isolate_finite_fibre_point {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p] (z : Z) :
    ∃ (A : Sq p) (W : Set A.V) (v : A.V), Etale A.u ∧ IsClopen W ∧
      v ∈ W ∧ A.v v = z ∧ ∀ w ∈ W, A.r w = A.r v → w = v := by
  let i := S.affineCover.idx (p z)
  let X := S.affineCover.X i
  letI : IsAffine X := inferInstance
  let e := X.isoSpec
  let g : Spec Γ(X, ⊤) ⟶ S := e.inv ≫ S.affineCover.f i
  haveI : IsOpenImmersion g := inferInstance
  obtain ⟨x, hx⟩ := S.affineCover.covers (p z)
  let y := e.hom x
  have hy : g y = p z := by
    rw [Scheme.Hom.comp_apply, show e.inv y = x from (Scheme.homeoOfIso e).symm_apply_apply x]
    exact hx
  obtain ⟨v, hv, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := g) z y hy.symm
  let V := pullback p g
  let r : V ⟶ Spec Γ(X, ⊤) := pullback.snd p g
  letI : IsFinite r := inferInstance
  letI : IsAffine V := isAffine_of_isAffineHom r
  let eV := V.isoSpec
  let φ := Spec.preimage (eV.inv ≫ r)
  have hφ : Spec.map φ = eV.inv ≫ r := Spec.map_preimage _
  letI : IsFinite (Spec.map φ) := hφ.symm ▸ inferInstanceAs (IsFinite (eV.inv ≫ r))
  letI : Algebra Γ(X, ⊤) Γ(V, ⊤) := φ.hom.toAlgebra
  letI : Module.Finite Γ(X, ⊤) Γ(V, ⊤) := (IsFinite.SpecMap_iff φ).mp inferInstance
  have hφ' : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(V, ⊤))) = eV.inv ≫ r := hφ
  have hV : IsPullback eV.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(V, ⊤)))) r (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ']⟩
  obtain ⟨A, T, t, hEt, hT, ht, hv', huniq⟩ :=
    isolate_spec_fibre_point Γ(X, ⊤) Γ(V, ⊤) (eV.hom v)
  letI := hEt
  have hpb := (A.pb.paste_horiz hV).paste_horiz (IsPullback.of_hasPullback p g)
  let A' : Sq p := ⟨A.U, A.V, A.u ≫ 𝟙 _ ≫ g, (A.v ≫ eV.inv) ≫ pullback.fst p g, A.r,
    by simpa only [Category.assoc] using hpb⟩
  refine ⟨A', T, t, inferInstanceAs (Etale (A.u ≫ 𝟙 _ ≫ g)), hT, ht, ?_, huniq⟩
  change ((A.v ≫ eV.inv) ≫ pullback.fst p g) t = z
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv',
    show eV.inv (eV.hom v) = v from (Scheme.homeoOfIso eV).symm_apply_apply v]
  exact hv

theorem exists_geometric_fibre_lift {V U : Scheme.{0}} (r : V ⟶ U) [IsFinite r]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ U) (v : V)
    (hv : r v = pt x) : ∃ z : gp Ω ⟶ V, z ≫ r = x ∧ pt z = v := by
  obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := x) v
    (IsLocalRing.closedPoint Ω) hv
  letI : IsFinite (pullback.snd r x) := inferInstance
  obtain ⟨z, hz, hzy⟩ := (geometric_sections_bijOn_points (pullback.snd r x)).surjOn
    (show y ∈ Set.univ from Set.mem_univ y)
  refine ⟨z ≫ pullback.fst r x, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, show z ≫ pullback.snd r x = 𝟙 _ from hz,
      Category.id_comp]
  · change pt z = y at hzy
    rw [pt_comp, hzy]
    exact hy

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.isolate_finite_fibre_point
#print axioms UpperTheory.Gal.TranscendenceTraces.exists_geometric_fibre_lift
