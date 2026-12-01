import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceFunctor

/-! An additive natural family of section maps at a fixed torsion
modulus extends uniquely across the correspondence sheaf. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical

namespace UpperTheory.Gal.TranscendenceTraces

variable {q : ℕ} {Z S : Scheme.{0}} {p : Z ⟶ S} {G J : Shv (ZMod q)}

private def familyLinear (t : Fam0 p G J) {U : Scheme.{0}} (u : U ⟶ S) :
    Sec G (pullback p u) →ₗ[ULift.{1} (ZMod q)] Sec J U where
  toFun := t.app (Sq.of p u)
  map_add' := map_add _
  map_smul' c a := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective c.down
    have hc : c = (n : ULift.{1} (ZMod q)) := by
      apply ULift.ext
      exact hn.symm
    rw [hc, RingHom.id_apply, Int.cast_smul_eq_zsmul]
    exact (map_zsmul (t.app (Sq.of p u)) n a).trans (Int.cast_smul_eq_zsmul _ n _).symm

private def familySum (t : Fam0 p G J) (U : Scheme.{0}) : DS p G U →ₗ[ULift.{1} (ZMod q)] Sec J U :=
  DirectSum.toModule _ _ _ fun u => familyLinear t u

private theorem familySum_inc (t : Fam0 p G J) {U : Scheme.{0}} (u : U ⟶ S)
    (a : Sec G (pullback p u)) :
    familySum t U (inc p G u a) = t.app (Sq.of p u) a :=
  DirectSum.toModule_lof _ _ _

private def familyPresheaf (t : Fam0 p G J) : phiP p G ⟶ J.obj where
  app U := ModuleCat.ofHom (familySum t U.unop)
  naturality U V g := ModuleCat.hom_ext (DS.hom_ext p fun u a => by
    change familySum t _ (DS.res p G g.unop (inc p G u a)) =
      Sec.res g.unop (familySum t _ (inc p G u a))
    rw [DS.res_inc p G g.unop u _ rfl, familySum_inc, familySum_inc]
    exact (t.nat (A := Sq.of p (g.unop ≫ u)) (B := Sq.of p u)
      ⟨g.unop, pbm p g.unop u _ rfl, rfl, pbm_fst .., pbm_snd ..⟩ a).symm)

theorem existsUnique_correspondenceHom (t : Fam0 p G J) :
    ∃! m : (phi p (ZMod q)).obj G ⟶ J,
      ∀ A a, Sec.map m ((phiE p G).app A a) = t.app A a := by
  let m : (phi p (ZMod q)).obj G ⟶ J :=
    ⟨sheafifyLift Scheme.etaleTopology (familyPresheaf t) J.property⟩
  have factor : toSheafify Scheme.etaleTopology (phiP p G) ≫ m.hom = familyPresheaf t :=
    toSheafify_sheafifyLift _ _ _
  have key (U : Scheme.{0}) (y : DS p G U) : Sec.map m (phiSec p G U y) = familySum t U y :=
    congrArg (fun φ => (φ.app (op U)).hom y) factor
  refine ⟨m, fun A a => ?_, fun m' hm' => ?_⟩
  · rw [phiE_app, key, familySum_inc]
    have hn := t.nat (A := Sq.of p A.u) (B := A)
      ⟨𝟙 _, A.cmp, Category.id_comp _, A.cmp_v, A.cmp_r.trans (Category.comp_id _).symm⟩ a
    change Sec.res (𝟙 A.U) (t.app A a) = t.app (Sq.of p A.u) (Sec.res A.cmp a) at hn
    rw [Sec.res_id] at hn
    exact hn.symm
  · apply Sheaf.hom_ext
    apply sheafifyLift_unique Scheme.etaleTopology (familyPresheaf t) J.property
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply DS.hom_ext p
    intro u a
    change Sec.map m' (phiSec p G U.unop (inc p G u a)) = familySum t U.unop (inc p G u a)
    exact (congrArg (Sec.map m') (phiE_of p G u a).symm).trans
      ((hm' (Sq.of p u) a).trans (familySum_inc t u a).symm)

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.existsUnique_correspondenceHom
