import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleAcyclicComplexLifting
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCochainLifting
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCoinducedResolution
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleHomComplexConeExactness
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSemilinearCohomologyEquivalence
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-! A bounded-below resolution by sheaves acyclic against free sheaves
computes cohomology of the simplicial chains. Apply this to restriction
of the chosen injective resolution. -/

noncomputable section

open CategoryTheory Limits Abelian AlgebraicGeometry Opposite
open CochainComplex CochainComplex.HomComplex

namespace GlobalTheory.EtC

local instance (R : Type) [CommRing R] : HasExt.{1} (Shv R) := hasExt_of_enoughInjectives _

private theorem mappingCone_ext_subsingleton {R : Type} [CommRing R] (A : Shv R)
    {C J : Cx R} (u : C ⟶ J) (hC : ∀ t (n : ℕ), Subsingleton (Ext.{1} A (C.X t) (n + 1)))
    (hJ : ∀ t, Injective (J.X t)) (t : ℤ) (n : ℕ) :
    Subsingleton (Ext.{1} A ((mappingCone u).X t) (n + 1)) := by
  let T := ShortComplex.mk ((mappingCone.inr u).f t) ((mappingCone.fst u).1.v t (t + 1) rfl)
    (by simp)
  have hT : T.ShortExact :=
    ({ r := (mappingCone.snd u).v t t (add_zero t)
       s := (mappingCone.inl u).v (t + 1) t (by omega)
       f_r := by simp [T]
       s_g := by simp [T]
       id := by rw [add_comm]; exact mappingCone.id_X u t (t + 1) rfl } : T.Splitting).shortExact
  apply subsingleton_of_forall_eq 0
  intro x
  have hz : x.comp (Ext.mk₀ T.g) (add_zero (n + 1)) = 0 := (hC (t + 1) n).elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ A hT x hz
  haveI : Injective (J.X t) := hJ t
  rw [show y = 0 from Ext.eq_zero_of_injective y, Ext.zero_comp] at hy
  exact hy.symm

private theorem cpush_bijective_of_cone {R : Type} [CommRing R]
    (K : Cx R) {I J : Cx R} (u : I ⟶ J)
    (h : ∀ m, Subsingleton (CohomologyClass K (mappingCone u) m)) (n : ℤ) :
    Function.Bijective (cpush K u n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, h₁⟩ := coneSeqTgt_exact R K u m
  obtain ⟨h₂, -, -⟩ := coneSeqTgt_exact R K u (m + 1)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (h₁ x).mp hx
    rw [(h m).elim y 0, map_zero]
  · intro y
    exact (h₂ y).mp ((h (m + 1)).elim _ _)

theorem cpush_bijective_of_free_acyclic_resolution {R : Type} [CommRing R]
    {C J : Cx R} [C.IsStrictlyGE 0] [J.IsStrictlyGE 0]
    (u : C ⟶ J) [QuasiIso u] (hJ : ∀ t, Injective (J.X t))
    (hC : ∀ t (P : PSh) (n : ℕ), Subsingleton (Ext.{1} ((free R).obj P) (C.X t) (n + 1)))
    (E : Spc) (n : ℤ) : Function.Bijective (cpush ((chains R).obj E) u n) := by
  let M := mappingCone u
  letI : M.IsStrictlyGE (-1) := isStrictlyGE_mappingCone u 0 0 (-1) (by omega) (by omega)
  letI : ((chains R).obj E).IsStrictlyLE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyLE
      (((chainsN R).obj E).extend ComplexShape.embeddingDownNat) 0)
  have hm : M.Acyclic := (quasiIso_iff_mappingCone_acyclic u).mp inferInstance
  apply cpush_bijective_of_cone
  intro m
  apply cohomology_subsingleton_of_component_lifts
  intro p m' m hp h' f hf
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = -(q : ℤ) := ⟨(-p).toNat, by omega⟩
  let e := chainsXIso R E q
  have hx (t : ℤ) (j : ℕ) : Subsingleton (Ext.{1} (((chains R).obj E).X (-(q : ℤ))) (M.X t) (j + 1)) :=
    mappingCone_ext_subsingleton _ u (fun t j => by
      let h := hC t (E.obj (op (SimplexCategory.mk q))) j
      apply subsingleton_of_forall_eq 0
      intro x
      have hz := h.elim ((Ext.mk₀ e.inv).comp x (zero_add (j + 1))) 0
      have hback := congrArg (fun y => (Ext.mk₀ e.hom).comp y (zero_add (j + 1))) hz
      rwa [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at hback) hJ t j
  subst m
  exact acyclic_lift_from _ M (-1) hm hx m' f hf

def restrIdentity {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (K : Cx S) :
    SemiMap K ((restrCx φ).obj K) where
  app _ _ := AddMonoidHom.id _
  nat _ _ _ := rfl
  comm _ _ _ _ := rfl

/-- A chain map gives an additive family on sections. -/
def semiOfChainMap {R : Type} [CommRing R] {K L : Cx R} (u : K ⟶ L) :
    SemiMap K L where
  app U s := ((u.f s).hom.app (op U)).hom.toAddMonoidHom
  nat g s a := (Sec.map_res (u.f s) g a).symm
  comm U s t a := congrArg (fun m => Sec.map m a) (u.comm s t)

/-- The sectionwise chain map acts on cohomology by postcomposition. -/
theorem semiOfChainMap_op {R : Type} [CommRing R] {K L : Cx R} (u : K ⟶ L)
    (E : Spc) (n : ℤ) (x : CohomologyClass ((chains R).obj E) K n) :
    (semiOfChainMap u).op.app E n x = cpush _ u n x := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [SemiMap.op_mk, cpush, cpost_mk]
  congr 1
  apply SemiMap.imgc_eq
  intro p s h U x
  rw [CochainEvaluation.ev_def, CochainEvaluation.ev_def]
  simp only [zcomp, Cocycle.mk_coe, Cocycle.ofHom_coe,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v, semiOfChainMap]
  rfl

theorem restriction_cohomology_equiv {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : Shv S) :
    ∃ ρ : SemiMap (res S F) (res R ((restrSh φ).obj F)),
      (∀ (U : Scheme.{0}) (a : Sec F U), ρ.app U 0 (Sec.map (resι S F) a) =
        Sec.map (resι R ((restrSh φ).obj F)) a) ∧
      ∀ (E : Spc) (n : ℤ), Function.Bijective (ρ.op.app E n) := by
  obtain ⟨u, hu⟩ := exists_restrResolutionMap φ F
  refine ⟨(semiOfChainMap u).comp (restrIdentity φ (res S F)), ?_, ?_⟩
  · intro U a
    have h := congrArg (fun f => Sec.map (f.f 0) (Sec.map (sglι ((restrSh φ).obj F)) a)) hu
    change _ = Sec.map (resι R ((restrSh φ).obj F)) a at h
    change Sec.map (u.f 0) (Sec.map (resι S F) a) = _
    rw [← h]
    unfold restrAug
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    rfl
  · intro E n
    haveI : QuasiIso (restrAug φ F ≫ u) := hu.symm ▸
      inferInstanceAs (QuasiIso (injectiveResolution ((restrSh φ).obj F)).ι')
    haveI : QuasiIso u := quasiIso_of_comp_left (restrAug φ F) u
    haveI : ((restrCx φ).obj (res S F)).IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact (restrSh φ).map_isZero ((injectiveResolution F).cochainComplex.isZero_of_isStrictlyGE 0 i hi)
    letI : (res R ((restrSh φ).obj F)).IsStrictlyGE 0 :=
      inferInstanceAs ((injectiveResolution ((restrSh φ).obj F)).cochainComplex.IsStrictlyGE 0)
    have hc t (P : PSh) (k : ℕ) :
        Subsingleton (Ext.{1} ((free R).obj P) (((restrCx φ).obj (res S F)).X t) (k + 1)) := by
      letI : Injective ((res S F).X t) :=
        inferInstanceAs (Injective ((injectiveResolution F).cochainComplex.X t))
      exact subsingleton_of_forall_eq 0 (restricted_injective_free_ext_eq_zero φ ((res S F).X t) P k)
    have hf := cpush_bijective_of_free_acyclic_resolution u (fun t =>
      inferInstanceAs (Injective ((injectiveResolution ((restrSh φ).obj F)).cochainComplex.X t))) hc E n
    have he := SemiMap.op_bijective_of_app_bijective (restrIdentity φ (res S F))
      (fun _ _ => Function.bijective_id) E n
    convert hf.comp he using 1
    funext x
    rw [SemiMap.op_comp, semiOfChainMap_op]
    rfl

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.restriction_cohomology_equiv
