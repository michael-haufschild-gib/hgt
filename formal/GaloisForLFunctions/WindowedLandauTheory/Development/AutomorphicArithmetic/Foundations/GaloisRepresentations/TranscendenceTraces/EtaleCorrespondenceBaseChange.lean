import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTorsionTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceComposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolutionComparison
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricFibreMultiplicity

/-! Pullback of a correspondence pulls back its section family and
its torsion étale trace. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S Z' S' : Scheme.{0}} {p : Z ⟶ S} {p' : Z' ⟶ S'} {g : S' ⟶ S} {v : Z' ⟶ Z}

def Sq.overBase (A : Sq p') (h : IsPullback v p' p g) : Sq p :=
  ⟨A.U, A.V, A.u ≫ g, A.v ≫ v, A.r, A.pb.paste_horiz h⟩

def Sq.To.overBase {A B : Sq p'} (t : A.To B) (h : IsPullback v p' p g) :
    (A.overBase h).To (B.overBase h) :=
  ⟨t.g, t.k, by simp only [Sq.overBase, ← Category.assoc, t.hu],
    by simp only [Sq.overBase, ← Category.assoc, t.hv], t.hr⟩

theorem isWt_baseChange {w : Wt Z} (hw : IsWt p w) (h : IsPullback v p' p g) :
    IsWt p' (w.comap v) := by
  intro A φ hφ
  obtain ⟨ψ, hψ, hs⟩ := hw (A.overBase h) φ hφ
  refine ⟨ψ, hψ, fun Ω _ _ x => (hs Ω x).trans ?_⟩
  refine finsum_mem_congr rfl fun z _ => ?_
  change w Ω (z ≫ (A.v ≫ v)) * φ (pt z) = w Ω ((z ≫ A.v) ≫ v) * φ (pt z)
  rw [Category.assoc]

variable {R R' : Type} [CommRing R] [CommRing R'] {I : Cx R'} {J : Cx R}

def Fam.baseChange (τ : Fam p I J) (h : IsPullback v p' p g) : Fam p' I J where
  deg s :=
    ⟨fun A => (τ.deg s).app (A.overBase h), fun {A B} t a => (τ.deg s).nat (t.overBase h) a⟩
  comm A s t a := τ.comm (A.overBase h) s t a

theorem Fam.op_baseChange (τ : Fam p I J) (h : IsPullback v p' p g)
    (n : ℤ) (x : CohomologyClass ((chains R').obj (sch.obj Z)) I n) :
    cpre (Cocycle.ofHom ((chains R).map (sch.map g))) J n n (zero_add n) (τ.op n x) =
      (τ.baseChange h).op n
        (cpre (Cocycle.ofHom ((chains R').map (sch.map v))) I n n (zero_add n) x) := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [Fam.op_mk]
  change CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map (sch.map g)))
    (τ.cocycleMap n a) (zero_add n)) =
      (τ.baseChange h).op n (CohomologyClass.mk (zcomp
        (Cocycle.ofHom ((chains R').map (sch.map v))) a (zero_add n)))
  rw [Fam.op_mk]
  apply congrArg CohomologyClass.mk
  symm
  apply Fam.cocycleMap_unique
  intro k s hs A
  change ev ((Cochain.ofHom ((chains R).map (sch.map g))).comp
      (τ.cocycleMap n a).1 (zero_add n)) k s hs A.U A.u =
    (τ.deg s).app (A.overBase h) (ev
      ((Cochain.ofHom ((chains R').map (sch.map v))).comp a.1 (zero_add n)) k s hs A.V A.v)
  rw [CochainEvaluation.ev_pull, CochainEvaluation.ev_pull]
  exact τ.cochainMap_image a.1 k s hs (A.overBase h)

theorem tateTrace_baseChange [IsFinite p] [IsFinite p'] {w : Wt Z} (hw : IsWt p w)
    {q : ℕ} [NeZero q] (hq : IsUnit (q : Γ(S, ⊤)))
    (h : IsPullback v p' p g) (n i : ℤ) (x : Ht q (sch.obj Z) n i) :
    pull _ (sch.map g) (tw q i) n (tateTrace hw hq n i x) =
      tateTrace (isWt_baseChange hw h)
        (show IsUnit (q : Γ(S', ⊤)) by simpa only [map_natCast] using hq.map g.appTop.hom)
        n i (pull _ (sch.map v) (tw q i) n x) := by
  let hq' : IsUnit (q : Γ(S', ⊤)) := by simpa only [map_natCast] using hq.map g.appTop.hom
  let τ := tateTraceFamily (i := i) hw hq
  let υ := tateTraceFamily (i := i) (isWt_baseChange hw h) hq'
  let y := pull _ (sch.map v) (tw q i) n x
  change pull _ (sch.map g) (tw q i) n (τ.op n x) = υ.op n y
  refine (τ.op_baseChange h n x).trans ?_
  refine correspondence_maps_cohomology_eq (τ.baseChange h) υ ?_ n y
  intro A a
  change ((τ.deg 0).app (A.overBase h)) (Sec.map (resι _ (tw q i)) a) =
    (υ.deg 0).app A (Sec.map (resι _ (tw q i)) a)
  rw [tateTraceFamily_aug hw hq (A.overBase h) a, tateTraceFamily_aug (isWt_baseChange hw h) hq' A a]
  apply congrArg (Sec.map (resι _ (tw q i)))
  apply IsSum.tw_unique (A := A) (w := w.comap v) (a := a)
  · intro Ω _ _ x
    refine (tateSectionTrace_isSum hw hq (A.overBase h) a Ω x).trans ?_
    refine finsum_mem_congr rfl fun z _ => ?_
    change w Ω (z ≫ (A.v ≫ v)) • Sec.res z a = w Ω ((z ≫ A.v) ≫ v) • Sec.res z a
    rw [Category.assoc]
  · exact tateSectionTrace_isSum (isWt_baseChange hw h) hq' A a

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTrace_baseChange
