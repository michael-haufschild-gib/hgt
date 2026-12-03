import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LanglandsStandardCosocles
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IrreducibleSingletonProduct

/-! A cuspidal representation is its own Langlands cosocle, indexed by the segment of length one. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open GlobalTheory.GLp

namespace GlobalTheory.LocLanglands

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

local notation "Fv" => HeightOneSpectrum.adicCompletion F v

theorem isLSeg_single (x : IrrGL Fv) (hx : x.IsCusp) : IsLSeg (Segment.single x hx) x := by
  have hterm : (Segment.single x hx).term = (fun _ : Fin 1 => x) :=
    funext fun i => Segment.term_single (v := v) x hx i
  unfold IsLSeg
  have h (y : Fin 1 → IrrGL Fv) (hy : y = fun _ => x) :
      ∃ hd : (∑ j, (y j).1) = x.1,
        IsCosocle x.2.rep.ρ (prodIrr v y (finSigmaFinEquiv.trans (finCongr hd))) := by
    subst y
    have hd : (∑ _ : Fin 1, x.1) = x.1 := Fin.sum_univ_one _
    exact ⟨hd, isCosocle_prodIrr_finOne v x hd⟩
  exact h _ hterm

theorem isL_single (x : IrrGL Fv) (hx : x.IsCusp) : IsL ({Segment.single x hx} : Multiset _) x := by
  have hd : (∑ _ : Fin 1, x.1) = x.1 := Fin.sum_univ_one _
  refine ⟨1, fun _ => x, hd, ⟨fun _ => Segment.single x hx, ?_, fun _ => isLSeg_single x hx⟩,
    isCosocle_prodIrr_finOne v x hd⟩
  refine ⟨by simp, fun i j hij => ?_⟩
  rw [show j = i from Subsingleton.elim j i] at hij
  exact (lt_irrefl _ hij).elim

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.isL_single
