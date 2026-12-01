import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTowerDeckAction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeEtaleSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.AbelianSchemeLaws.FiniteEtaleGeometricCardinality

/-! A normal level inclusion is a Galois cover. Its degree is the
relative index of the two level groups. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3

def IsGalois {W X : Scheme.{0}} (c : W ⟶ X) (G : Type) [Group G] (a : G → (W ⟶ W)) : Prop :=
  IsFinite c ∧ Etale c ∧ Surjective c ∧ a 1 = 𝟙 W ∧
    (∀ g h, a (g * h) = a g ≫ a h) ∧ Splits c c a

theorem IsGalois.finrank_eq {W X : Scheme.{0}} {c : W ⟶ X} {G : Type}
    [Group G] [Finite G] {a : G → (W ⟶ W)} (h : IsGalois c G a) (x : X) :
    c.finrank x = Nat.card G := by
  haveI : IsFinite c := h.1
  haveI : Etale c := h.2.1
  haveI : Surjective c := h.2.2.1
  obtain ⟨w, hw⟩ := Surjective.surj (f := c) x
  let Ω := AlgebraicClosure (W.residueField w)
  let z : sp Ω ⟶ W := GlobalTheory.geomPt W w
  let y : sp Ω ⟶ X := z ≫ c
  have hy : y (IsLocalRing.closedPoint Ω) = x :=
    (congrArg c (GlobalTheory.geomPt_apply W w _)).trans hw
  let b (g : G) : {z' : sp Ω ⟶ W // z' ≫ c = y} :=
    ⟨z ≫ a g, by rw [Category.assoc, h.2.2.2.2.2.1]⟩
  have hb : Function.Bijective b := by
    constructor
    · intro g g' he
      have he' := congrArg (fun u : {z' : sp Ω ⟶ W // z' ≫ c = y} => u.1) he
      obtain ⟨g₀, -, huniq⟩ := existsUnique_of_splits h.2.2.2.2.2 Ω z (z ≫ a g) (b g).2
      exact (huniq g rfl).trans (huniq g' he'.symm).symm
    · rintro ⟨z', hz'⟩
      obtain ⟨g, hg, -⟩ := existsUnique_of_splits h.2.2.2.2.2 Ω z z' hz'
      exact ⟨g, Subtype.ext hg⟩
  have hc := (GlobalTheory.FinEt.card_points_eq_finrank c y (IsLocalRing.closedPoint Ω)).2
  rw [hy] at hc
  exact hc.symm.trans (Nat.card_congr (Equiv.ofBijective b hb)).symm

namespace Tower

variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {i j : X.ι}

theorem isGalois_of_normal (hle : X.K i ≤ X.K j)
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) :
    letI := X.normal_subgroupOf hn
    IsGalois (X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2)
      (X.LevelGroup (i := i) (j := j)) (X.levelDeckMap hn) := by
  letI := X.normal_subgroupOf hn
  let c := X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2
  haveI : Etale c := X.etale i j _ _
  refine ⟨X.fin i j _ _, inferInstance, X.onto i j _ _,
    X.levelDeckMap_one hn, X.levelDeckMap_mul hn, ?_⟩
  refine splits_of_geometricPoints c c (X.levelDeckMap hn)
    (X.levelDeckMap_comp_transition hn hle) ?_
  intro Ω _ _ x y hxy
  exact X.existsUnique_levelDeckMap hn hle x y hxy

end Tower

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.IsGalois.finrank_eq
#print axioms UpperTheory.Gal.G3.Tower.isGalois_of_normal
