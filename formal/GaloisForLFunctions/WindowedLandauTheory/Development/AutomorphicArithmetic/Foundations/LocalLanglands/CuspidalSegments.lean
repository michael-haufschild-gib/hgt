import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.CuspidalCorrespondence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSumInvariants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSegment

/-! A cuspidal segment consists of successive real unramified
twists. Its Weil–Deligne parameter has one special monodromy
string on its initial cuspidal parameter. -/

noncomputable section

open NumberField IsDedekindDomain Polynomial
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.GLp GlobalTheory.WeilDeligne GlobalTheory.Reciprocity

namespace GlobalTheory.LocLanglands

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} {h : IsPlaceOver A v}

/-- A nonempty interval of unramified twists of a cuspidal class. -/
structure Segment (k : Type) [Field k] [TopologicalSpace k] where
  first : IrrGL k
  isCusp_first : first.IsCusp
  len : ℕ
  len_pos : 0 < len

local notation "Fv" => HeightOneSpectrum.adicCompletion F v

namespace Segment

def term (Δ : Segment Fv) (j : Fin Δ.len) : IrrGL Fv :=
  Δ.first.unramifiedTwist v (j.val : ℝ)

theorem isCusp_term (Δ : Segment Fv) (j : Fin Δ.len) : (Δ.term j).IsCusp :=
  Δ.isCusp_first.detTwist _ (isOpen_ker_completionAbsPow v (j.val : ℝ))

def terms (Δ : Segment Fv) : List (IrrGL Fv) := List.ofFn Δ.term

def parameter (r : IrrGL Fv → WD h) (Δ : Segment Fv) : WD h := (r Δ.first).lpSegment Δ.len

variable {r : IrrGL (v.adicCompletion F) → WD h} {α : Weil h →* (v.adicCompletion F)ˣ} {hα : IsLocalArtin F Ω α}

theorem charpoly_parameter (H : IsCuspidalCorrespondence hα r) (Δ : Segment Fv) (σ : Weil h) :
    (Δ.parameter r).charpoly σ = (Δ.terms.map fun x => (r x).charpoly σ).prod := by
  rw [parameter, WD.charpoly_segment, terms, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro j _
  change ((r Δ.first).lpTw (j.val : ℝ)).charpoly σ =
    (r (Δ.first.unramifiedTwist v (j.val : ℝ))).charpoly σ
  exact congrArg (fun a : WD h => a.charpoly σ) (H.unramified Δ.first Δ.isCusp_first _).symm

theorem dim_parameter (H : IsCuspidalCorrespondence hα r) (Δ : Segment Fv) :
    (Δ.parameter r).lpDim = (Δ.terms.map Sigma.fst).sum := by
  rw [parameter, WD.lpDim_segment, H.rank _ Δ.isCusp_first, terms, List.map_ofFn, List.sum_ofFn]
  simp [term, Nat.mul_comm]

end Segment

def segSum (r : IrrGL Fv → WD h) (l : List (Segment Fv)) : WD h :=
  WD.sumList (l.map (Segment.parameter r))

theorem segSum_perm (r : IrrGL Fv → WD h) {l l' : List (Segment Fv)} (hp : l.Perm l') :
    segSum r l = segSum r l' :=
  WD.sumList_perm (hp.map (Segment.parameter r))

variable {r : IrrGL (v.adicCompletion F) → WD h} {α : Weil h →* (v.adicCompletion F)ˣ} {hα : IsLocalArtin F Ω α}

theorem charpoly_segSum (H : IsCuspidalCorrespondence hα r) (l : List (Segment Fv)) (σ : Weil h) :
    (segSum r l).charpoly σ =
      ((l.flatMap Segment.terms).map fun x => (r x).charpoly σ).prod := by
  rw [segSum, WD.charpoly_sumList, List.map_map]
  induction l with
  | nil => rfl
  | cons Δ l ih =>
    rw [List.map_cons, List.prod_cons, Function.comp_apply, Segment.charpoly_parameter H, ih,
      List.flatMap_cons, List.map_append, List.prod_append]

theorem dim_segSum (H : IsCuspidalCorrespondence hα r) (l : List (Segment Fv)) :
    (segSum r l).lpDim = ((l.flatMap Segment.terms).map Sigma.fst).sum := by
  rw [segSum, WD.lpDim_sumList, List.map_map]
  induction l with
  | nil => rfl
  | cons Δ l ih =>
    rw [List.map_cons, List.sum_cons, Function.comp_apply, Segment.dim_parameter H, ih,
      List.flatMap_cons, List.map_append, List.sum_append]

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.charpoly_segSum
#print axioms GlobalTheory.LocLanglands.dim_segSum
