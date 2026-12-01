import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeHodgeTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeRelativeFormsSplitTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.HodgeTraceTower

/-! Trace on Hodge cohomology satisfies the sum formula after an étale splitting. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Opposite

namespace UpperTheory.Gal.G3

open GlobalTheory.SchemeCohomology

local instance (X : TopCat.{0}) : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} X) :=
  hasExt_of_enoughInjectives _

private theorem cohomology_map_sum_top {X : Scheme.{0}} {F G : X.Modules}
    {J : Type} [Fintype J] (φ : J → (F ⟶ G)) (n : ℕ) (x : CohomologyOn F ⊤ n) :
    CohomologyOn.map (∑ j, φ j) ⊤ n x = ∑ j, CohomologyOn.map (φ j) ⊤ n x := by
  let P := SheafOfModules.toSheaf X.ringCatSheaf
  change (x : Ext _ _ n).comp (Ext.mk₀ (P.map (∑ j, φ j))) (add_zero n) =
    ∑ j, (x : Ext _ _ n).comp (Ext.mk₀ (P.map (φ j))) (add_zero n)
  rw [Functor.map_sum, Ext.mk₀_sum, Ext.comp_sum]

variable {k : Type} [Field k] {Z Y W : Scheme.{0}} {p : Z ⟶ sp k}
  {q : Y ⟶ sp k} {r : W ⟶ sp k} {s : Y ⟶ Z} {c : W ⟶ Z}

private theorem hodgePullback_pushforward_lift [IsAffineHom s] (hs : s ≫ p = q)
    {σ : W ⟶ Y} (hσ : σ ≫ s = c) (hσr : σ ≫ q = r) (a b : ℕ)
    (z : PushforwardFormsCohomology q s a b) :
    hodgePullback hσr a b (formsPushforwardEquiv hs a b z) =
      CohomologyOn.pullback c (liftFormsPullback hσ hσr a) ⊤ b z := by
  subst c
  let P := SheafOfModules.toSheaf Z.ringCatSheaf
  let Q := SheafOfModules.toSheaf Y.ringCatSheaf
  let F := relativeForms q a
  let G := relativeForms r a
  let T := TopCat.Sheaf.pushforward AddCommGrpCat.{0} s.base
  let φ := Q.map (relativeFormsPullback hσr a)
  let ψ := P.map (liftFormsPullback (rfl : σ ≫ s = σ ≫ s) hσr a)
  have hψ : T.map φ = ψ := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro u
    change (relativeFormsPullback hσr a).app (s ⁻¹ᵁ U.unop) u =
      (liftFormsPullback (rfl : σ ≫ s = σ ≫ s) hσr a).app U.unop u
    exact (liftFormsPullback_refl_app hσr a U.unop u).symm
  have hcomp := abelianCohomologyPullback_comp s.base σ.base
    (F := P.obj ((Scheme.Modules.pushforward s).obj F)) (G := Q.obj F)
    (L := (SheafOfModules.toSheaf W.ringCatSheaf).obj G) (𝟙 _) φ (⊤ : Z.Opens) b z
  have hc := congrArg
    (fun m => abelianCohomologyPullback (σ ≫ s).base m (⊤ : Z.Opens) b z)
    ((Category.id_comp (T.map φ)).trans hψ)
  have h₁ := CohomologyOn.pullback_apply σ (relativeFormsPullback hσr a) ⊤ b
    (formsPushforwardEquiv hs a b z)
  have h₂ := CohomologyOn.pullback_apply (σ ≫ s)
    (liftFormsPullback (rfl : σ ≫ s = σ ≫ s) hσr a) ⊤ b z
  exact h₁.trans (hcomp.trans (hc.trans h₂.symm))

theorem hodgeTrace_isTr {Z Y : Scheme.{0}} {p : Z ⟶ sp k} {q : Y ⟶ sp k}
    {s : Y ⟶ Z} [IsFinite s] [Etale s] (hs : s ≫ p = q) (a b : ℕ) :
    (hodge k a b).IsTr p q s (hodgeTrace hs a b) := by
  intro W r c hc J _ σ hσr hsp x
  let hσ := hsp.choose
  let E := formsPushforwardEquiv hs a b
  obtain ⟨z, rfl⟩ := E.surjective x
  change hodgePullback hc a b (hodgeTrace hs a b (E z)) =
    ∑ j, hodgePullback (hσr j) a b (E z)
  have ht : hodgeTrace hs a b (E z) = CohomologyOn.map (relativeFormsTrace hs a) ⊤ b z := by
    change CohomologyOn.map (relativeFormsTrace hs a) ⊤ b (E.symm (E z)) = _
    rw [E.symm_apply_apply]
  rw [ht]
  let C := CohomologyOn.pushforwardComparison c (relativeForms r a) ⊤ b
  let μ (j : J) := liftFormsPullback (hσ j) (hσr j) a
  calc
    _ = C (CohomologyOn.map (relativeFormsPullback hc a) ⊤ b
        (CohomologyOn.map (relativeFormsTrace hs a) ⊤ b z)) := rfl
    _ = C (CohomologyOn.map (∑ j, μ j) ⊤ b z) := by
      rw [CohomologyOn.map_comp_top, relativeFormsTrace_split hs hc hσ hσr hsp]
    _ = ∑ j, C (CohomologyOn.map (μ j) ⊤ b z) := by
      rw [cohomology_map_sum_top, map_sum]
    _ = _ := Finset.sum_congr rfl fun j _ =>
      (hodgePullback_pushforward_lift hs (hσ j) (hσr j) a b z).symm

theorem hodge_good [CharZero k] (a b : ℕ) : (hodge k a b).Good where
  inj := fun _ _ _ hc _ _ _ _ h => h.hodge_injective hc a b
  tr := fun _ _ _ _ _ hs => ⟨hodgeTrace hs a b, hodgeTrace_isTr hs a b⟩

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.hodgeTrace_isTr
#print axioms UpperTheory.Gal.G3.hodge_good
