import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondencePushforward
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCompositeCorrespondence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTorsionTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolutionComparison
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightDegree

/-! Pushing forward a weight sums its values over intermediate
geometric fibres. The induced trace is the composite trace
preceded by pullback to its source. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {W Z S : Scheme.{0}} {r : W ⟶ Z} {p : Z ⟶ S} [IsFinite r] [IsFinite p]
    {w : Wt W}

private theorem weighted_sum_pullSource {M : Type*} [AddCommGroup M] (A : Sq p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ A.U)
    (a : (gp Ω ⟶ A.V) → M) :
    ∑ᶠ z ∈ fib (Sq.pullSource r p A).r x,
        w Ω (z ≫ (Sq.pullSource r p A).v) • a (z ≫ pullback.snd r A.v) =
      ∑ᶠ y ∈ fib A.r x, (Wt.push r w) Ω (y ≫ A.v) • a y := by
  let j := pullback.snd r A.v
  let k := pullback.fst r A.v
  letI : IsFinite j := inferInstanceAs (IsFinite (pullback.snd r A.v))
  letI : IsFinite A.r := A.finite
  let c (z : gp Ω ⟶ pullback r A.v) := w Ω (z ≫ k) • a (z ≫ j)
  refine (sum_fibre_comp j A.r x c).trans ?_
  refine finsum_mem_congr rfl fun y _ => ?_
  have hfin : (fib j y).Finite := GlobalTheory.FinEt.finite_geometric_fibre j y
  have hbij : Set.BijOn (fun z : gp Ω ⟶ pullback r A.v => z ≫ k)
      (fib j y) (fib r (y ≫ A.v)) :=
    GlobalTheory.FinEt.fibre_bijOn_of_isPullback (IsPullback.of_hasPullback r A.v) y
  have he (z : gp Ω ⟶ pullback r A.v) (hz : z ∈ fib j y) : c z = w Ω (z ≫ k) • a y :=
    congrArg (fun q => w Ω (z ≫ k) • a q) (show z ≫ j = y from hz)
  refine (finsum_mem_congr rfl he).trans ?_
  have hsum := finsum_mem_eq_of_bijOn (fun z : gp Ω ⟶ pullback r A.v => z ≫ k)
    hbij (fun z _ => rfl) (f := fun z => w Ω (z ≫ k)) (g := fun z => w Ω z)
  change _ = (∑ᶠ z ∈ fib r (y ≫ A.v), w Ω z) • a y
  rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_smul]

theorem isWt_pushforward (hw : IsWt (r ≫ p) w) : IsWt p (Wt.push r w) := by
  intro A φ hφ
  let B := Sq.pullSource r p A
  let j := pullback.snd r A.v
  obtain ⟨ψ, hψ, hs⟩ := hw B (φ ∘ j) (hφ.comp_continuous j.continuous)
  refine ⟨ψ, hψ, fun Ω _ _ x => (hs Ω x).trans ?_⟩
  have e := weighted_sum_pullSource (r := r) (p := p) (w := w) A x (fun y => φ (pt y))
  simp only [zsmul_eq_mul, pt_comp] at e
  exact e

private theorem IsSum.pushforward {R : Type} [CommRing R] {F : Shv R} {A : Sq p}
    {a : Sec F A.V} {b : Sec F A.U}
    (h : IsSum w (Sq.pullSource r p A) (Sec.res (pullback.snd r A.v) a) b) :
    IsSum (Wt.push r w) A a b := by
  intro Ω _ _ x
  refine (h Ω x).trans ?_
  have e := weighted_sum_pullSource (r := r) (p := p) (w := w) A x (fun y => Sec.res y a)
  refine Eq.trans ?_ e
  refine finsum_mem_congr rfl fun z _ => ?_
  rw [← Sec.res_comp]

theorem tateTrace_pushforward (hw : IsWt (r ≫ p) w) {q : ℕ} [NeZero q]
    (hq : IsUnit (q : Γ(S, ⊤))) (n i : ℤ) (x : Ht q (sch.obj Z) n i) :
    tateTrace hw hq n i (pull _ (sch.map r) (tw q i) n x) =
      tateTrace (isWt_pushforward hw) hq n i x := by
  let τ := tateTraceFamily (i := i) hw hq
  let υ := tateTraceFamily (i := i) (isWt_pushforward hw) hq
  change τ.op n _ = υ.op n x
  refine (τ.op_pushforward r p n x).trans ?_
  refine correspondence_maps_cohomology_eq (Fam.pushforward r p τ) υ ?_ n x
  intro A a
  let B := Sq.pullSource r p A
  let j := pullback.snd r A.v
  have h₁ := tateTraceFamily_aug hw hq B (Sec.res j a)
  have h₂ := tateTraceFamily_aug (isWt_pushforward hw) hq A a
  change (τ.deg 0).app B (Sec.res j (Sec.map (resι _ (tw q i)) a)) =
    (υ.deg 0).app A (Sec.map (resι _ (tw q i)) a)
  rw [← Sec.map_res]
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply congrArg (Sec.map (resι _ (tw q i)))
  apply IsSum.tw_unique (A := A) (w := Wt.push r w) (a := a)
  · exact (tateSectionTrace_isSum hw hq B (Sec.res j a)).pushforward
  · exact tateSectionTrace_isSum (isWt_pushforward hw) hq A a

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTrace_pushforward
