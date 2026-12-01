import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.NormalAffineGeometricWeights
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceBaseChange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightLocality
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightUniqueness

/-! Generic multiplicity weights are unique by dense agreement.
They restrict to open pullbacks and glue on an open cover. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem IsGenericMultiplicityWeight.openRestriction {Z S : Scheme.{0}}
    {p : Z ⟶ S} {w : Wt Z} (hp : IsGenericMultiplicityWeight p w) (A : Sq p)
    [IsOpenImmersion A.u] : IsGenericMultiplicityWeight A.r (w.comap A.v) := by
  obtain ⟨hwt, hgen⟩ := hp
  refine ⟨isWt_baseChange hwt A.pb, ?_⟩
  intro Ω _ _ z hz
  have hsq : (z ≫ A.v) ≫ p = (z ≫ A.r) ≫ A.u := by
    rw [Category.assoc, Category.assoc, A.pb.w]
  have hz' : IsComponentGeneric (pt ((z ≫ A.v) ≫ p)) := by
    rw [hsq, pt_comp]
    exact (componentGeneric_open A.u (pt (z ≫ A.r))).mpr hz
  rw [geometricFibreMultiplicity_baseChange A.pb]
  exact hgen Ω (z ≫ A.v) hz'


theorem genericMultiplicityWeight_agree_on_overlap {Z S : Scheme.{0}} {p : Z ⟶ S}
    [IsFinite p] (A B : Sq p) [IsOpenImmersion A.u] [IsOpenImmersion B.u] {w : Wt A.V} {w' : Wt B.V}
    (hw : IsGenericMultiplicityWeight A.r w) (hw' : IsGenericMultiplicityWeight B.r w')
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : gp Ω ⟶ A.V) (z' : gp Ω ⟶ B.V)
    (hz : z ≫ A.v = z' ≫ B.v) : w Ω z = w' Ω z' := by
  have hc : pullback.fst A.u B.u ≫ A.u = pullback.snd A.u B.u ≫ B.u := pullback.condition
  have hP : IsPullback (pullback.fst p (pullback.fst A.u B.u ≫ A.u))
      (pullback.snd p (pullback.fst A.u B.u ≫ A.u)) p (pullback.fst A.u B.u ≫ A.u) :=
    IsPullback.of_hasPullback _ _
  have hP' : IsPullback (pullback.fst p (pullback.fst A.u B.u ≫ A.u))
      (pullback.snd p (pullback.fst A.u B.u ≫ A.u)) p (pullback.snd A.u B.u ≫ B.u) := by
    rw [← hc]
    exact hP
  have eA : pullback.fst p (pullback.fst A.u B.u ≫ A.u) ≫ p =
      (pullback.snd p (pullback.fst A.u B.u ≫ A.u) ≫ pullback.fst A.u B.u) ≫ A.u := by
    rw [Category.assoc]
    exact hP.w
  have eB : pullback.fst p (pullback.fst A.u B.u ≫ A.u) ≫ p =
      (pullback.snd p (pullback.fst A.u B.u ≫ A.u) ≫ pullback.snd A.u B.u) ≫ B.u := by
    rw [Category.assoc]
    exact hP'.w
  let C : Sq A.r := ⟨pullback A.u B.u, pullback p (pullback.fst A.u B.u ≫ A.u), pullback.fst A.u B.u,
    A.pb.lift _ _ eA, pullback.snd p (pullback.fst A.u B.u ≫ A.u),
    IsPullback.of_right (by rw [A.pb.lift_fst]; exact hP) (A.pb.lift_snd _ _ _) A.pb⟩
  let C' : Sq B.r := ⟨pullback A.u B.u, pullback p (pullback.fst A.u B.u ≫ A.u), pullback.snd A.u B.u,
    B.pb.lift _ _ eB, pullback.snd p (pullback.fst A.u B.u ≫ A.u),
    IsPullback.of_right (by rw [B.pb.lift_fst]; exact hP') (B.pb.lift_snd _ _ _) B.pb⟩
  haveI : IsOpenImmersion C.u := inferInstanceAs (IsOpenImmersion (pullback.fst A.u B.u))
  haveI : IsOpenImmersion C'.u := inferInstanceAs (IsOpenImmersion (pullback.snd A.u B.u))
  have h1 : IsGenericMultiplicityWeight (pullback.snd p (pullback.fst A.u B.u ≫ A.u)) (w.comap C.v) := hw.openRestriction C
  have h2 : IsGenericMultiplicityWeight (pullback.snd p (pullback.fst A.u B.u ≫ A.u)) (w'.comap C'.v) := hw'.openRestriction C'
  haveI : IsFinite (pullback.snd p (pullback.fst A.u B.u ≫ A.u)) := MorphismProperty.of_isPullback hP ‹_›
  have hE : w.comap C.v = w'.comap C'.v :=
    h1.1.eq_of_agree_dense h2.1 (dense_componentGeneric _) fun Ω _ _ y hy => by
      rw [h1.2 Ω y hy, h2.2 Ω y hy]
  have e1 : (z ≫ A.r) ≫ A.u = (z' ≫ B.r) ≫ B.u := by
    rw [Category.assoc, Category.assoc, ← A.pb.w, ← B.pb.w, ← Category.assoc, ← Category.assoc, hz]
  have e2 : (z ≫ A.v) ≫ p = pullback.lift (z ≫ A.r) (z' ≫ B.r) e1 ≫ pullback.fst A.u B.u ≫ A.u := by
    rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, A.pb.w]
  let z0 : gp Ω ⟶ pullback p (pullback.fst A.u B.u ≫ A.u) :=
    pullback.lift (z ≫ A.v) (pullback.lift (z ≫ A.r) (z' ≫ B.r) e1) e2
  have hz0 : z0 ≫ C.v = z := by
    apply A.pb.hom_ext
    · change (z0 ≫ A.pb.lift _ _ eA) ≫ A.v = _
      rw [Category.assoc, A.pb.lift_fst]
      exact pullback.lift_fst _ _ _
    · change (z0 ≫ A.pb.lift _ _ eA) ≫ A.r = _
      rw [Category.assoc, A.pb.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst]
  have hz0' : z0 ≫ C'.v = z' := by
    apply B.pb.hom_ext
    · change (z0 ≫ B.pb.lift _ _ eB) ≫ B.v = _
      rw [Category.assoc, B.pb.lift_fst, ← hz]
      exact pullback.lift_fst _ _ _
    · change (z0 ≫ B.pb.lift _ _ eB) ≫ B.r = _
      rw [Category.assoc, B.pb.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
  have := congrFun (congrFun (congrFun (congrFun hE Ω) ‹_›) ‹_›) z0
  simpa only [Wt.comap, hz0, hz0'] using this

private theorem lift_ex {Z S : Scheme.{0}} {p : Z ⟶ S} (A : Sq p) [IsOpenImmersion A.u] {Ω : Type} [Field Ω]
    (z : gp Ω ⟶ Z) (hz : pt (z ≫ p) ∈ Set.range A.u) : ∃ l : gp Ω ⟶ A.V, l ≫ A.v = z := by
  have hr : Set.range (z ≫ p) ⊆ Set.range A.u := by
    rintro _ ⟨t, rfl⟩
    rw [pt_eq]
    exact hz
  exact ⟨A.pb.lift z (IsOpenImmersion.lift A.u (z ≫ p) hr) (IsOpenImmersion.lift_fac _ _ _).symm,
    A.pb.lift_fst _ _ _⟩


theorem exists_genericMultiplicityWeight_of_open_cover {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p]
    (h : ∀ s : S, ∃ (A : Sq p) (w : Wt A.V), IsOpenImmersion A.u ∧ s ∈ Set.range A.u ∧
      IsGenericMultiplicityWeight A.r w) :
    ∃ w, IsGenericMultiplicityWeight p w := by
  choose A w hopen hmem hw using h
  have hl : ∀ (Ω : Type) [Field Ω] (z : gp Ω ⟶ Z), ∃ l : gp Ω ⟶ (A (pt (z ≫ p))).V, l ≫ (A (pt (z ≫ p))).v = z := by
    intro Ω _ z
    haveI := hopen (pt (z ≫ p))
    exact lift_ex _ z (hmem _)
  choose l hlv using hl
  let W : Wt Z := fun Ω _ _ z => w (pt (z ≫ p)) Ω (l Ω z)
  have hcomap : ∀ t, W.comap (A t).v = w t := by
    intro t
    funext Ω _ _ z
    haveI := hopen t
    haveI := hopen (pt ((z ≫ (A t).v) ≫ p))
    exact genericMultiplicityWeight_agree_on_overlap (A _) (A t) (hw _) (hw t) (l Ω (z ≫ (A t).v)) z (hlv Ω _)
  refine ⟨W, IsWt.of_open_cover (w := W) fun s => ⟨A s, hopen s, hmem s, ?_⟩, ?_⟩
  · rw [hcomap s]
    exact (hw s).1
  · intro Ω _ _ z hz
    set s := pt (z ≫ p) with hs
    haveI := hopen s
    have hz' : IsComponentGeneric (pt (l Ω z ≫ (A s).r)) := by
      rw [← componentGeneric_open (A s).u, ← pt_comp, Category.assoc, ← (A s).pb.w, ← Category.assoc, hlv Ω z]
      exact hz
    have h1 := (hw s).2 Ω (l Ω z) hz'
    have h2 := geometricFibreMultiplicity_baseChange (A s).pb
    change w s Ω (l Ω z) = _
    rw [h1, h2]
    change geometricFibreMultiplicity p Ω (l Ω z ≫ (A s).v) = _
    rw [hlv Ω z]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.exists_genericMultiplicityWeight_of_open_cover
