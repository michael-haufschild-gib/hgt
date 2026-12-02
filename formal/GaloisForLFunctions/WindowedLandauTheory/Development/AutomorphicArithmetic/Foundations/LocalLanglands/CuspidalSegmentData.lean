import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionUnramifiedTwist

/-! A segment is a nonempty string of successive real unramified
twists of one cuspidal class. -/

noncomputable section

open NumberField IsDedekindDomain GlobalTheory.GLp GlobalTheory.Reciprocity

namespace GlobalTheory.LocLanglands

/-- A nonempty interval of unramified twists of a cuspidal class. -/
structure Segment (k : Type) [Field k] [TopologicalSpace k] where
  first : IrrGL k
  isCusp_first : first.IsCusp
  len : ℕ
  len_pos : 0 < len

namespace Segment

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

local notation "Fv" => HeightOneSpectrum.adicCompletion F v

def term (Δ : Segment Fv) (j : Fin Δ.len) : IrrGL Fv :=
  Δ.first.unramifiedTwist v (j.val : ℝ)

theorem isCusp_term (Δ : Segment Fv) (j : Fin Δ.len) : (Δ.term j).IsCusp :=
  Δ.isCusp_first.detTwist _ (isOpen_ker_completionAbsPow v (j.val : ℝ))

def terms (Δ : Segment Fv) : List (IrrGL Fv) := List.ofFn Δ.term

def single (x : IrrGL Fv) (hx : x.IsCusp) : Segment Fv :=
  ⟨x, hx, 1, Nat.one_pos⟩

@[simp] theorem term_single (x : IrrGL Fv) (hx : x.IsCusp) (i : Fin (single x hx).len) :
    (single x hx).term i = x := by
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.2
  simp only [term, single, hi, Nat.cast_zero, IrrGL.unramifiedTwist_zero]

end Segment

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.Segment.isCusp_term
#print axioms GlobalTheory.LocLanglands.Segment.term_single
