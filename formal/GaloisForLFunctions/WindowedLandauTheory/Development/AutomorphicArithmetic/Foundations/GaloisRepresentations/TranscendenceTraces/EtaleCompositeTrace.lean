import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCompositeCorrespondence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTorsionTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolutionComparison

/-! The product of admissible weights is admissible on a composite.
The augmented section map is the iterated weighted fibre sum. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

open CompositeCorrespondence

variable {W Z S : Scheme.{0}} {r : W ⟶ Z} {p : Z ⟶ S}

def Wt.mul (r : W ⟶ Z) (u : Wt W) (v : Wt Z) : Wt W :=
  fun Ω _ _ z => u Ω z * v Ω (z ≫ r)

variable [IsFinite r] [IsFinite p] {u : Wt W} {v : Wt Z}

theorem isWt_comp (hu : IsWt r u) (hv : IsWt p v) : IsWt (r ≫ p) (Wt.mul r u v) := by
  intro A φ hφ
  let B := outerSquare r p A
  let C := innerSquare r p A
  letI : IsFinite B.r := B.finite
  letI : IsFinite C.r := C.finite
  have hcomp : C.r ≫ B.r = A.r := innerMap_snd r p A
  obtain ⟨ψ, hψ, hψs⟩ := hu C φ hφ
  obtain ⟨η, hη, hηs⟩ := hv B ψ hψ
  refine ⟨η, hη, fun Ω _ _ x => ?_⟩
  refine (hηs Ω x).trans ?_
  let c : (gp Ω ⟶ A.V) → ℤ := fun z => Wt.mul r u v Ω (z ≫ A.v) * φ (pt z)
  have hfib : fib A.r x = fib (C.r ≫ B.r) x := congrArg (fun f => fib f x) hcomp.symm
  refine Eq.trans ?_ ((@sum_fibre_comp C.V B.V B.U C.r B.r (C.finite) (B.finite) Ω _ x _ _ c).symm.trans
    (finsum_mem_congr hfib.symm (fun _ _ => rfl)))
  refine finsum_mem_congr rfl fun y _ => ?_
  refine (congrArg (fun d : ℤ => v Ω (y ≫ B.v) * d) (hψs Ω y)).trans ?_
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun z hz => ?_
  have hy : z ≫ C.r = y := hz
  have hc : C.r ≫ B.v = A.v ≫ r := innerMap_fst r p A
  change v Ω (y ≫ B.v) * (u Ω (z ≫ A.v) * φ (pt z)) =
    (u Ω (z ≫ A.v) * v Ω ((z ≫ A.v) ≫ r)) * φ (pt z)
  have hbase : y ≫ B.v = (z ≫ A.v) ≫ r := calc
    y ≫ B.v = (z ≫ C.r) ≫ B.v := congrArg (fun t : gp Ω ⟶ B.V => t ≫ B.v) hy.symm
    _ = z ≫ (C.r ≫ B.v) := Category.assoc _ _ _
    _ = z ≫ (A.v ≫ r) := congrArg (fun t : A.V ⟶ Z => z ≫ t) hc
    _ = (z ≫ A.v) ≫ r := (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun t : gp Ω ⟶ Z => (u Ω (z ≫ A.v) * v Ω t) * φ (pt z)) hbase)
  ac_rfl

private theorem IsSum.comp {R : Type} [CommRing R] {F : Shv R}
    (A : Sq (r ≫ p)) {a : Sec F A.V} {b : Sec F (outerSquare r p A).V} {c : Sec F A.U}
    (hb : IsSum u (innerSquare r p A) a b) (hc : IsSum v (outerSquare r p A) b c) :
    IsSum (Wt.mul r u v) A a c := by
  intro Ω _ _ x
  let B := outerSquare r p A
  let C := innerSquare r p A
  letI : IsFinite B.r := B.finite
  letI : IsFinite C.r := C.finite
  have hcomp : C.r ≫ B.r = A.r := innerMap_snd r p A
  refine (hc Ω x).trans ?_
  let c : (gp Ω ⟶ A.V) → _ := fun z => Wt.mul r u v Ω (z ≫ A.v) • Sec.res z a
  have hfib : fib A.r x = fib (C.r ≫ B.r) x := congrArg (fun f => fib f x) hcomp.symm
  refine Eq.trans ?_ ((@sum_fibre_comp C.V B.V B.U C.r B.r (C.finite) (B.finite) Ω _ x _ _ c).symm.trans
    (finsum_mem_congr hfib.symm (fun _ _ => rfl)))
  refine finsum_mem_congr rfl fun y _ => ?_
  refine (congrArg (fun d : Sec F (gp Ω) => v Ω (y ≫ B.v) • d) (hb Ω y)).trans ?_
  let d : (gp Ω ⟶ C.V) → Sec F (gp Ω) := fun z => u Ω (z ≫ C.v) • Sec.res z a
  have hfinite : (fib C.r y).Finite := @GlobalTheory.FinEt.finite_geometric_fibre _ _ C.r (C.finite) Ω _ y
  change (zsmulAddGroupHom (v Ω (y ≫ B.v))) (∑ᶠ z ∈ fib C.r y, d z) = _
  refine ((zsmulAddGroupHom (v Ω (y ≫ B.v))).map_finsum_mem d hfinite).trans ?_
  refine finsum_mem_congr rfl fun z hz => ?_
  have hy : z ≫ C.r = y := hz
  have he : C.r ≫ B.v = A.v ≫ r := innerMap_fst r p A
  change v Ω (y ≫ B.v) • (u Ω (z ≫ A.v) • Sec.res z a) =
    (u Ω (z ≫ A.v) * v Ω ((z ≫ A.v) ≫ r)) • Sec.res z a
  have hbase : y ≫ B.v = (z ≫ A.v) ≫ r := calc
    y ≫ B.v = (z ≫ C.r) ≫ B.v := congrArg (fun t : gp Ω ⟶ B.V => t ≫ B.v) hy.symm
    _ = z ≫ (C.r ≫ B.v) := Category.assoc _ _ _
    _ = z ≫ (A.v ≫ r) := congrArg (fun t : A.V ⟶ Z => z ≫ t) he
    _ = (z ≫ A.v) ≫ r := (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun t : gp Ω ⟶ Z =>
    (u Ω (z ≫ A.v) * v Ω t) • Sec.res z a) hbase)
  rw [← mul_smul, mul_comm]

theorem tateTrace_comp (hu : IsWt r u) (hv : IsWt p v) {q : ℕ} [NeZero q]
    (hq : IsUnit (q : Γ(S, ⊤))) (n i : ℤ) (x : Ht q (sch.obj W) n i) :
    tateTrace (isWt_comp hu hv) hq n i x =
      tateTrace hv hq n i (tateTrace hu
        (show IsUnit (q : Γ(Z, ⊤)) by simpa only [map_natCast] using hq.map p.appTop.hom) n i x) := by
  let hqZ : IsUnit (q : Γ(Z, ⊤)) := by simpa only [map_natCast] using hq.map p.appTop.hom
  let σ := tateTraceFamily (i := i) hu hqZ
  let τ := tateTraceFamily (i := i) hv hq
  let υ := tateTraceFamily (i := i) (isWt_comp hu hv) hq
  change υ.op n x = τ.op n (σ.op n x)
  rw [← op_composeFamily r p σ τ]
  refine correspondence_maps_cohomology_eq _ _ ?_ _ _
  intro A a
  let B := outerSquare r p A
  let C := innerSquare r p A
  change ((υ.deg 0).app A) (Sec.map (resι _ (tw q i)) a) =
    ((τ.deg 0).app B) (((σ.deg 0).app C) (Sec.map (resι _ (tw q i)) a))
  let b := (tateSectionTrace hu hqZ).app C a
  have h₁ := tateTraceFamily_aug (isWt_comp hu hv) hq A a
  have h₂ := tateTraceFamily_aug hu hqZ C a
  have h₃ := tateTraceFamily_aug hv hq B b
  refine h₁.trans (Eq.trans ?_ (h₃.symm.trans (congrArg ((τ.deg 0).app B) h₂.symm)))
  apply congrArg (Sec.map (resι _ (tw q i)))
  exact (tateSectionTrace_isSum (isWt_comp hu hv) hq A a).tw_unique
    (IsSum.comp A (tateSectionTrace_isSum hu hqZ C a) (tateSectionTrace_isSum hv hq B _))

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTrace_comp
