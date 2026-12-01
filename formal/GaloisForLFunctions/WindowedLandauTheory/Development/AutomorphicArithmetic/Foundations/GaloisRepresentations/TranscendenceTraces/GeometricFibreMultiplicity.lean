import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightedSections
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Length

/-! Geometric fibre multiplicity is the length of the local ring
at a geometric point. It is preserved by base change and by open
restriction on the source. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

def Wt.comap {Y X : Scheme.{0}} (w : Wt X) (f : Y ⟶ X) : Wt Y :=
  fun Ω _ _ z => w Ω (z ≫ f)

private abbrev stalkLength (X : Scheme.{0}) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)

def geometricFibreMultiplicity {Z S : Scheme.{0}} (p : Z ⟶ S) : Wt Z :=
  fun Ω _ _ z =>
    let s : gp Ω ⟶ pullback p (z ≫ p) := pullback.lift z (𝟙 _) (Category.id_comp _).symm
    (stalkLength (pullback p (z ≫ p)) (pt s)).toNat

theorem ringLength_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Module.length A A = Module.length B B := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso.symm

private theorem stalkLength_open {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    stalkLength X x = stalkLength Y (f x) := by
  letI := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion f›).2 x
  exact (ringLength_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm

theorem geometricFibreMultiplicity_baseChange {V U Z S : Scheme.{0}} {v : V ⟶ Z} {r : V ⟶ U}
    {p : Z ⟶ S} {u : U ⟶ S} (h : IsPullback v r p u) :
    geometricFibreMultiplicity r = (geometricFibreMultiplicity p).comap v := by
  funext Ω _ _ z
  have hw : (z ≫ r) ≫ u = (z ≫ v) ≫ p := by
    simp only [Category.assoc, h.w]
  have hP : IsPullback (pullback.fst r (z ≫ r) ≫ v) (pullback.snd r (z ≫ r)) p ((z ≫ v) ≫ p) := by
    rw [← hw]
    exact (IsPullback.of_hasPullback r (z ≫ r)).paste_horiz h
  let s : gp Ω ⟶ pullback r (z ≫ r) := pullback.lift z (𝟙 _) (Category.id_comp _).symm
  let t : gp Ω ⟶ pullback p ((z ≫ v) ≫ p) := pullback.lift (z ≫ v) (𝟙 _) (Category.id_comp _).symm
  have hst : s ≫ hP.isoPullback.hom = t := by
    apply pullback.hom_ext
    · rw [Category.assoc, hP.isoPullback_hom_fst]
      simp only [s, t, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, hP.isoPullback_hom_snd]
      simp only [s, t, pullback.lift_snd]
  have he := stalkLength_open hP.isoPullback.hom (pt s)
  rw [← pt_comp, hst] at he
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) he

theorem geometricFibreMultiplicity_open {W Z S : Scheme.{0}} (j : W ⟶ Z) [IsOpenImmersion j]
    (p : Z ⟶ S) : geometricFibreMultiplicity (j ≫ p) = (geometricFibreMultiplicity p).comap j := by
  funext Ω _ _ z
  let s : gp Ω ⟶ pullback (j ≫ p) (z ≫ j ≫ p) :=
    pullback.lift z (𝟙 _) (Category.id_comp _).symm
  let t : gp Ω ⟶ pullback p ((z ≫ j) ≫ p) :=
    pullback.lift (z ≫ j) (𝟙 _) (Category.id_comp _).symm
  let m := pullback.map (j ≫ p) (z ≫ j ≫ p) p ((z ≫ j) ≫ p) j (𝟙 _) (𝟙 S)
    (by simp) (by simp)
  letI : IsOpenImmersion m := by infer_instance
  have hst : s ≫ m = t := by
    apply pullback.hom_ext
    · simp only [m, pullback.map, Category.assoc, pullback.lift_fst, s, t, pullback.lift_fst_assoc]
    · simp only [m, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id, s, t]
  have he := stalkLength_open m (pt s)
  rw [← pt_comp, hst] at he
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) he

theorem geometricFibreMultiplicity_section {V : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : V ⟶ gp Ω) (z : gp Ω ⟶ V) (hz : z ≫ r = 𝟙 _) :
    geometricFibreMultiplicity r Ω z = (stalkLength V (pt z)).toNat := by
  letI : IsIso (z ≫ r) := hz.symm ▸ inferInstanceAs (IsIso (𝟙 (gp Ω)))
  let s : gp Ω ⟶ pullback r (z ≫ r) := pullback.lift z (𝟙 _) (Category.id_comp _).symm
  have he := stalkLength_open (pullback.fst r (z ≫ r)) (pt s)
  have hs : s ≫ pullback.fst r (z ≫ r) = z := pullback.lift_fst _ _ _
  rw [← pt_comp, hs] at he
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) he

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.geometricFibreMultiplicity_baseChange
#print axioms UpperTheory.Gal.TranscendenceTraces.geometricFibreMultiplicity_open
