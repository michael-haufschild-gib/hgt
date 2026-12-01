import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleLocalLifting
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateTwistFreeModule
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleInjectiveSections
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.ZModModuleDivisibility

/-! In a Tate twist or an injective étale module sheaf over ZMod Q,
a section killed by one factor of Q is locally in the image of the other. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

def LocallyDivisible {Q : ℕ} (F : Shv (ZMod Q)) (q e : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (x : Sec F U), e • x = 0 →
    Loc U fun V g => ∃ y : Sec F V, Sec.res g x = q • y

theorem locallyDivisible_of_injective {Q : ℕ} [NeZero Q] {q e : ℕ} (hQ : q * e = Q)
    (F : Shv (ZMod Q)) [Injective F] : LocallyDivisible F q e := by
  intro U x hx
  letI := sec_injective (ZMod Q) F U
  obtain ⟨y, hy⟩ := div_of_injective Q (F.obj.obj (op U)) e q (by rwa [mul_comm]) x hx
  exact Loc.of_forall fun V g => ⟨Sec.res g y, by rw [hy]; exact map_nsmul ((F.obj.map g.op).hom) _ _⟩

theorem locallyDivisible_tateTwist {Q : ℕ} [NeZero Q] {q e : ℕ} (hQ : q * e = Q) (i : ℤ) :
    LocallyDivisible (tw Q i) q e := by
  intro U x hx
  let P := Scheme.Γ ⋙ twF Q i
  let φ := toSheafify Scheme.etaleTopology P
  refine (toSheafify_locally_lifts P U x).bind fun V g ⟨p, hp⟩ => ?_
  have he : (φ.app (op V)).hom (e • p) = 0 := by
    rw [map_nsmul, hp]
    change e • ((tw Q i).obj.map g.op).hom x = 0
    rw [← map_nsmul, hx, map_zero]
  refine (toSheafify_locally_zero P V (e • p) he).bind fun W k hk => ?_
  by_cases hW : Nonempty W
  · letI : Nontrivial Γ(W, ⊤) := (W.presheaf.germ ⊤ hW.some trivial).hom.domain_nontrivial
    letI : Module.Free (ULift.{1} (ZMod Q)) (P.obj (op W)) :=
      TwFree.twist_free Q Γ(W, ⊤) i
    have hzero : e • ((P.map k.op).hom p) = 0 := by
      rw [← map_nsmul]
      exact hk
    obtain ⟨y, hy⟩ := flat_dvd Q q e hQ (P.obj (op W)) ((P.map k.op).hom p) hzero
    have hnat : (φ.app (op W)).hom ((P.map k.op).hom p) =
        Sec.res k ((φ.app (op V)).hom p) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.naturality k.op)) p
    let y' : Sec (tw Q i) W := (φ.app (op W)).hom y
    have h' : Sec.res (F := tw Q i) k (Sec.res g x) = q • y' := by
      refine (congrArg (Sec.res (F := tw Q i) k) hp.symm).trans (hnat.symm.trans ?_)
      exact (congrArg ((φ.app (op W)).hom) hy).trans (map_nsmul ((φ.app (op W)).hom) _ _)
    have heq : Sec.res (k ≫ g) x = q • y' := (Sec.res_comp k g x).trans h'
    refine Loc.of_forall fun Z a => ⟨Sec.res a y', ?_⟩
    rw [Category.assoc, Sec.res_comp, heq]
    exact map_nsmul ((tw Q i).obj.map a.op).hom _ _
  · letI : IsEmpty W := not_nonempty_iff.mp hW
    exact ⟨⊥, Scheme.bot_mem_grothendieckTopology W, fun _ _ h => h.elim⟩

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.locallyDivisible_tateTwist
#print axioms GlobalTheory.EtC.locallyDivisible_of_injective
