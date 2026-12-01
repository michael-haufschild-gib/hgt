import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTorsionTraceReduction

/-! Compatible torsion traces define a trace on adic cohomology,
then a linear trace on rational adic cohomology by scalar extension. -/

noncomputable section

open CategoryTheory AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    (l : ℕ) [Fact l.Prime]

local instance : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩

private theorem tateTrace_redStep (hw : IsWt p w) (hl : IsUnit (l : Γ(S, ⊤)))
    (n i : ℤ) (k : ℕ) (x : HtL l (k + 1) (sch.obj Z) n i) :
    redStep l k (sch.obj S) n i (tateTrace (q := l ^ (k + 1)) hw (by
      simpa only [Nat.cast_pow] using hl.pow (k + 1)) n i x) =
        tateTrace (q := l ^ k) hw (by simpa only [Nat.cast_pow] using hl.pow k) n i
          (redStep l k (sch.obj Z) n i x) := by
  exact tateTrace_reduce (pow_dvd_pow l (Nat.le_succ k)) i hw
    (by simpa only [Nat.cast_pow] using hl.pow (k + 1)) n x

def tateTraceHl (hw : IsWt p w) (hl : IsUnit (l : Γ(S, ⊤))) (n i : ℤ) :
    Hl l (sch.obj Z) n i →ₗ[ℤ_[l]] Hl l (sch.obj S) n i := by
  let T (k : ℕ) := tateTrace hw (show IsUnit (↑(l ^ k) : Γ(S, ⊤)) by
    rw [Nat.cast_pow]
    exact hl.pow k) n i
  refine
    { toFun := fun x => ⟨fun k => T k (x.val k), fun k => ?_⟩
      map_add' := fun x y => Subtype.ext (funext fun k => (T k).map_add (x.val k) (y.val k))
      map_smul' := fun r x => Subtype.ext (funext fun k => (T k).map_smul (PadicInt.toZModPow k r) (x.val k)) }
  exact (tateTrace_redStep l hw hl n i k (x.val (k + 1))).trans (congrArg (T k) (x.2 k))

def tateTraceHQ (hw : IsWt p w) (hl : IsUnit (l : Γ(S, ⊤))) (n i : ℤ) :
    HQ l (sch.obj Z) n i →ₗ[ℚ_[l]] HQ l (sch.obj S) n i :=
  (tateTraceHl l hw hl n i).baseChange ℚ_[l]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTraceHQ
