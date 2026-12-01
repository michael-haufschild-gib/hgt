import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTracePushforward
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.AdicEtaleTrace

/-! Trace followed by pullback on the source is multiplication by
the total weight when that weight is constant. The identity
correspondence acts by its scalar on sections and cocycles. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {S : Scheme.{0}}

private def Sq.identityLift (A : Sq (𝟙 S)) : A.U ⟶ A.V :=
  A.pb.lift A.u (𝟙 A.U) (by simp)

private theorem Sq.identityLift_source (A : Sq (𝟙 S)) : A.identityLift ≫ A.v = A.u :=
  A.pb.lift_fst _ _ _

private theorem Sq.identityLift_proj (A : Sq (𝟙 S)) : A.identityLift ≫ A.r = 𝟙 A.U :=
  A.pb.lift_snd _ _ _

private theorem Sq.identityLift_natural {A B : Sq (𝟙 S)} (t : A.To B) :
    A.identityLift ≫ t.k = t.g ≫ B.identityLift := by
  apply B.pb.hom_ext
  · calc
      (A.identityLift ≫ t.k) ≫ B.v = A.identityLift ≫ A.v := by rw [Category.assoc, t.hv]
      _ = A.u := A.identityLift_source
      _ = t.g ≫ B.u := t.hu.symm
      _ = (t.g ≫ B.identityLift) ≫ B.v := by rw [Category.assoc, B.identityLift_source]
  · calc
      (A.identityLift ≫ t.k) ≫ B.r = A.identityLift ≫ A.r ≫ t.g := by rw [Category.assoc, t.hr]
      _ = t.g := by rw [← Category.assoc, A.identityLift_proj, Category.id_comp]
      _ = (t.g ≫ B.identityLift) ≫ B.r := by rw [Category.assoc, B.identityLift_proj, Category.comp_id]

private theorem fib_identity {Ω : Type} [Field Ω] (A : Sq (𝟙 S)) (x : gp Ω ⟶ A.U) :
    fib A.r x = {x ≫ A.identityLift} := by
  ext z
  change z ≫ A.r = x ↔ z = x ≫ A.identityLift
  constructor
  · intro hz
    apply A.pb.hom_ext
    · have hA : A.v = A.r ≫ A.u := by simpa only [Category.comp_id] using A.pb.w
      calc
        z ≫ A.v = (z ≫ A.r) ≫ A.u := by rw [hA, Category.assoc]
        _ = (x ≫ A.identityLift) ≫ A.v := by rw [hz, Category.assoc, A.identityLift_source]
    · rw [Category.assoc, A.identityLift_proj, Category.comp_id, hz]
  · rintro rfl
    rw [Category.assoc, A.identityLift_proj, Category.comp_id]

private theorem isWt_const_identity (d : ℤ) : IsWt (𝟙 S) (Wt.const S d) := by
  intro A φ hφ
  refine ⟨fun u => d * φ (A.identityLift u),
    (hφ.comp_continuous A.identityLift.continuous).comp (fun a => d * a), ?_⟩
  intro Ω _ _ x
  rw [fib_identity A x, finsum_mem_singleton, pt_comp]
  rfl

private def scalarIdentitySections {R : Type} [CommRing R] (F : Shv R) (d : ℤ) : Fam0 (𝟙 S) F F where
  app A := (zsmulAddGroupHom d).comp (Sec.restrictionAddHom F A.identityLift)
  nat {A B} t a := by
    change Sec.res t.g (d • Sec.res B.identityLift a) = d • Sec.res A.identityLift (Sec.res t.k a)
    rw [Sec.res_zsmul, ← Sec.res_comp, ← Sec.res_comp, Sq.identityLift_natural t]

private theorem map_zsmul_section {R : Type} [CommRing R] {F G : Shv R}
    (φ : F ⟶ G) {U : Scheme.{0}} (d : ℤ) (a : Sec F U) :
    Sec.map φ (d • a) = d • Sec.map φ a :=
  map_zsmul (φ.hom.app (op U)).hom _ _

private def scalarIdentityFamily {R : Type} [CommRing R] (I : Cx R) (d : ℤ) : Fam (𝟙 S) I I where
  deg s := scalarIdentitySections (I.X s) d
  comm A s t a := by
    change Sec.map (I.d s t) (d • Sec.res A.identityLift a) = d • Sec.res A.identityLift (Sec.map (I.d s t) a)
    rw [map_zsmul_section, Sec.map_res]

private theorem scalarIdentityFamily_op {R : Type} [CommRing R] (I : Cx R) (d n : ℤ)
    (x : CohomologyClass ((chains R).obj (sch.obj S)) I n) :
    (scalarIdentityFamily I d).op n x = d • x := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [Fam.op_mk, ← show CohomologyClass.mk (d • a) = d • CohomologyClass.mk a from
    map_zsmul (CohomologyClass.mkAddMonoidHom ((chains R).obj (sch.obj S)) I n) _ _]
  apply congrArg CohomologyClass.mk
  apply Fam.cocycleMap_unique
  intro k s hs A
  change ev (d • a.1) k s hs A.U A.u = d • Sec.res A.identityLift (ev a.1 k s hs A.V A.v)
  rw [CochainEvaluation.ev_zsmul, CochainEvaluation.ev_res]
  exact congrArg (fun g : A.U ⟶ S => d • ev a.1 k s hs A.U g) A.identityLift_source.symm

theorem tateTrace_identity (d : ℤ) {q : ℕ} [NeZero q]
    (hq : IsUnit (q : Γ(S, ⊤))) (n i : ℤ) (x : Ht q (sch.obj S) n i) :
    tateTrace (isWt_const_identity d) hq n i x = d • x := by
  let τ := tateTraceFamily (i := i) (isWt_const_identity (S := S) d) hq
  let υ := scalarIdentityFamily (S := S) (res (ZMod q) (tw q i)) d
  change τ.op n x = d • x
  refine (correspondence_maps_cohomology_eq τ υ ?_ n x).trans (scalarIdentityFamily_op _ _ _ _)
  intro A a
  rw [show τ = _ from rfl, tateTraceFamily_aug]
  change Sec.map (resι (ZMod q) (tw q i)) _ = d • Sec.res A.identityLift (Sec.map (resι _ (tw q i)) a)
  rw [← Sec.map_res, ← map_zsmul_section]
  apply congrArg (Sec.map (resι (ZMod q) (tw q i)))
  apply IsSum.tw_unique (A := A) (w := Wt.const S d) (a := a)
  · exact tateSectionTrace_isSum (isWt_const_identity d) hq A a
  · intro Ω _ _ y
    rw [fib_identity A y, finsum_mem_singleton, Sec.res_zsmul, ← Sec.res_comp]
    rfl

theorem tateTrace_pull_of_constant_total {Z : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    (hw : IsWt p w) (d : ℤ) (hd : Wt.push p w = Wt.const S d) {q : ℕ} [NeZero q]
    (hq : IsUnit (q : Γ(S, ⊤))) (n i : ℤ) (x : Ht q (sch.obj S) n i) :
    tateTrace hw hq n i (pull _ (sch.map p) (tw q i) n x) = d • x := by
  have hwi : IsWt (p ≫ 𝟙 S) w := by simpa only [Category.comp_id] using hw
  have h₁ := tateTrace_pushforward hwi hq n i x
  simp only [Category.comp_id] at h₁
  refine h₁.trans ?_
  have hWeight (w' : Wt S) (h' : IsWt (𝟙 S) w') (he : w' = Wt.const S d) :
      tateTrace h' hq n i x = d • x := by
    subst w'
    exact tateTrace_identity d hq n i x
  exact hWeight _ (isWt_pushforward hwi) hd

theorem tateTraceHl_pull_of_constant_total {Z : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    (hw : IsWt p w) (d : ℤ) (hd : Wt.push p w = Wt.const S d)
    (l : ℕ) [Fact l.Prime] (hl : IsUnit (l : Γ(S, ⊤))) (n i : ℤ) (x : Hl l (sch.obj S) n i) :
    tateTraceHl l hw hl n i (pullHl l (sch.map p) n i x) = d • x := by
  apply Subtype.ext
  funext k
  letI : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  exact tateTrace_pull_of_constant_total hw d hd (q := l ^ k)
    (by simpa only [Nat.cast_pow] using hl.pow k) n i (x.val k)

theorem tateTraceHQ_pull_of_constant_total {Z : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    (hw : IsWt p w) (d : ℤ) (hd : Wt.push p w = Wt.const S d)
    (l : ℕ) [Fact l.Prime] (hl : IsUnit (l : Γ(S, ⊤))) (n i : ℤ)
    (x : HQ l (sch.obj S) n i) :
    tateTraceHQ l hw hl n i (pullHQ l (sch.map p) n i x) = d • x := by
  unfold tateTraceHQ pullHQ
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      tateTraceHl_pull_of_constant_total hw d hd l hl n i y]
    simp only [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTraceHQ_pull_of_constant_total
