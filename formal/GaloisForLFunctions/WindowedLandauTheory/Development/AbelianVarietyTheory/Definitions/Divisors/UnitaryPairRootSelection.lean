import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.RegularUnitaryPairs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! With at most one positive-line signature, a monic characteristic polynomial admits a root selection at every relevant place. -/

noncomputable section

open Matrix NumberField GlobalTheory.LKTrip
open scoped TensorProduct Classical

namespace GlobalTheory.LKMid

variable {p : ℕ} [Fact p.Prime]

def scal (G : HTGroup p) (a : G.Fˣ) : G.Cˣ := Units.map (algebraMap G.F G.C).toMonoidHom a

theorem scal_val (G : HTGroup p) (a : G.Fˣ) : ((scal G a : G.Cˣ) : G.C) = algebraMap G.F G.C a := rfl

theorem sh_algebraMap (G : HTGroup p) (x : G.F) :
    sh G (algebraMap G.F G.C x) = algebraMap G.F G.C (IsCMField.complexConj G.F x) := G.star_F x

theorem sh_one_eq (G : HTGroup p) : sh G 1 = 1 := by simp [sh]

def Pair.ofScalar (G : HTGroup p) (hn : G.n = 1) (a : G.Fˣ) (c : ℚˣ)
    (h : (a : G.F) * IsCMField.complexConj G.F a = algebraMap ℚ G.F c) : Pair G where
  β := 1
  γ := scal G a
  c := c
  sym := sh_one_eq G
  sim := by
    rw [scal_val, Units.val_one, mul_one, mul_one, sh_algebraMap, ← map_mul, h]
    exact (IsScalarTower.algebraMap_apply ℚ G.F G.C _).symm
  reg := by
    rw [scal_val, minpoly.eq_X_sub_C, hn]
    exact ⟨Polynomial.natDegree_X_sub_C _, Polynomial.separable_X_sub_C⟩
  trivAf := ⟨1, 1, by simp [Triv, inC]⟩
  trivR := ⟨1, by simp [Triv, inC]⟩

theorem Pair.ofScalar_pol (G : HTGroup p) (hn : G.n = 1) (a : G.Fˣ) (c : ℚˣ)
    (h : (a : G.F) * IsCMField.complexConj G.F a = algebraMap ℚ G.F c) :
    (Pair.ofScalar G hn a c h).pol = Polynomial.X - Polynomial.C (a : G.F) := by
  show minpoly G.F (algebraMap G.F G.C (a : G.F)) = _
  exact minpoly.eq_X_sub_C _ _

theorem exists_isSel (G : HTGroup p) (h : G.a ≤ 1) : ∃ sel, IsSel G sel := by
  by_cases h0 : ∃ v : InfinitePlace G.F, sigPosH (G.gram_herm v) = 1
  · obtain ⟨v0, hv0⟩ := h0
    refine ⟨fun P => if hP : 0 < (P.map v0.embedding).degree then (Complex.exists_root hP).choose else 0, ?_⟩
    intro v hv P hm hd
    have h1 : Fintype.card {v : InfinitePlace G.F // sigPosH (G.gram_herm v) = 1} ≤ 1 := h
    have hvv : v = v0 := congrArg Subtype.val (Fintype.card_le_one_iff.1 h1 ⟨v, hv⟩ ⟨v0, hv0⟩)
    subst hvv
    have hP : 0 < (P.map v.embedding).degree := by
      rw [Polynomial.degree_eq_natDegree (hm.map _).ne_zero, hm.natDegree_map, hd]
      exact_mod_cast G.n_pos
    simp only [dif_pos hP]
    rw [← Polynomial.eval_map]
    exact (Complex.exists_root hP).choose_spec
  · exact ⟨0, fun v hv _ _ _ => absurd ⟨v, hv⟩ h0⟩

theorem exists_isSel_of_isSimple (G : HTGroup p) (h : IsSimple G) : ∃ sel, IsSel G sel :=
  exists_isSel G h.2.le

end GlobalTheory.LKMid

#print axioms GlobalTheory.LKMid.Pair.ofScalar_pol
#print axioms GlobalTheory.LKMid.exists_isSel_of_isSimple
