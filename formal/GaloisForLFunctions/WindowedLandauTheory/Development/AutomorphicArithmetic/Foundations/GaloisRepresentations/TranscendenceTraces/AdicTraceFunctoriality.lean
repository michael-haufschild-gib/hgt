import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.AdicEtaleTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceBaseChange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCompositeTrace

/-! Pullback and composition identities of torsion traces pass
to the adic limit and its rational scalar extension. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct

namespace UpperTheory.Gal.TranscendenceTraces

variable (l : ℕ) [Fact l.Prime]

private theorem unit_modulus_pull {X Y : Scheme.{0}} (g : X ⟶ Y)
    (hl : IsUnit (l : Γ(Y, ⊤))) : IsUnit (l : Γ(X, ⊤)) := by
  simpa only [map_natCast] using hl.map g.appTop.hom

section BaseChange

variable {Z S Z' S' : Scheme.{0}} {p : Z ⟶ S} {p' : Z' ⟶ S'} {g : S' ⟶ S} {v : Z' ⟶ Z}
    [IsFinite p] [IsFinite p'] {w : Wt Z} (hw : IsWt p w) (h : IsPullback v p' p g)
    (hl : IsUnit (l : Γ(S, ⊤)))

theorem tateTraceHl_baseChange (n i : ℤ) (x : Hl l (sch.obj Z) n i) :
    pullHl l (sch.map g) n i (tateTraceHl l hw hl n i x) =
      tateTraceHl l (isWt_baseChange hw h) (unit_modulus_pull l g hl)
        n i (pullHl l (sch.map v) n i x) := by
  apply Subtype.ext
  funext k
  letI : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  exact tateTrace_baseChange hw
    (q := l ^ k) (by simpa only [Nat.cast_pow] using hl.pow k) h n i (x.val k)

theorem tateTraceHQ_baseChange (n i : ℤ) (x : HQ l (sch.obj Z) n i) :
    pullHQ l (sch.map g) n i (tateTraceHQ l hw hl n i x) =
      tateTraceHQ l (isWt_baseChange hw h) (unit_modulus_pull l g hl)
        n i (pullHQ l (sch.map v) n i x) := by
  unfold pullHQ tateTraceHQ
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    simp only [LinearMap.baseChange_tmul]
    exact congrArg (fun u => a ⊗ₜ[ℤ_[l]] u) (tateTraceHl_baseChange l hw h hl n i y)
  | add x y hx hy => simp only [map_add, hx, hy]

end BaseChange

section Composition

variable {W Z S : Scheme.{0}} {r : W ⟶ Z} {p : Z ⟶ S} [IsFinite r] [IsFinite p]
    {u : Wt W} {v : Wt Z} (hu : IsWt r u) (hv : IsWt p v)
    (hl : IsUnit (l : Γ(S, ⊤)))

theorem tateTraceHl_comp (n i : ℤ) (x : Hl l (sch.obj W) n i) :
    tateTraceHl l (isWt_comp hu hv) hl n i x =
      tateTraceHl l hv hl n i (tateTraceHl l hu (unit_modulus_pull l p hl) n i x) := by
  apply Subtype.ext
  funext k
  letI : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  exact tateTrace_comp hu hv
    (q := l ^ k) (by simpa only [Nat.cast_pow] using hl.pow k) n i (x.val k)

theorem tateTraceHQ_comp (n i : ℤ) (x : HQ l (sch.obj W) n i) :
    tateTraceHQ l (isWt_comp hu hv) hl n i x =
      tateTraceHQ l hv hl n i (tateTraceHQ l hu (unit_modulus_pull l p hl) n i x) := by
  unfold tateTraceHQ
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    simp only [LinearMap.baseChange_tmul]
    exact congrArg (fun u => a ⊗ₜ[ℤ_[l]] u) (tateTraceHl_comp l hu hv hl n i y)
  | add x y hx hy => simp only [map_add, hx, hy]

end Composition

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTraceHQ_baseChange
#print axioms UpperTheory.Gal.TranscendenceTraces.tateTraceHQ_comp
