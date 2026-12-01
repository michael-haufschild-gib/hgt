import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLabelCoordinates
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentIntegralConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalBlockCartanDecomposition

/-! A character on a parabolic inside a block-diagonal Levi is
determined by its diagonal values if it is trivial on integral
matrices. Cartan decomposition handles the common diagonal blocks,
and the unipotent part is conjugate into the integral group. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

def leviBlockParabolic (b : Fin n → ℕ) : Subgroup (GL (Fin n) K) :=
  (blockDiagonalGL (R := K) e).range ⊓ blockParabolic K b

local notation "γ" => parabolicLabel d e

def leviBlockParabolicDiagonal (b : Fin n → ℕ) (a : Fin n → ℤ) :
    leviBlockParabolic (K := K) e b := by
  refine ⟨localDiagPow K a, ?_, localDiagPow_mem_blockParabolic b a⟩
  apply (mem_blockDiagonalGL_range_iff e _).2
  intro i j hij
  rw [localDiagPow_val, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg γ h))]

theorem exists_diagPow_eq_of_integral_trivial (b : Fin n → ℕ)
    (h : leviBlockParabolic (K := K) e b) :
    ∃ a : Fin n → ℤ, ∀ {D : Type*} [CommMonoid D]
      (χ : leviBlockParabolic (K := K) e b →* D),
      (∀ k : leviBlockParabolic (K := K) e b, k.val ∈ localIntegralGL K → χ k = 1) →
      χ h = χ (leviBlockParabolicDiagonal e b a) := by
  classical
  obtain ⟨m', d', e', hb⟩ := exists_blockCoordinates b
  subst b
  let b := parabolicLabel d' e'
  let H := leviBlockParabolic (K := K) e b
  let p : blockParabolic K b := ⟨h.val, h.2.2⟩
  let l : GL (Fin n) K := (blockDiagonalPart e' p).val
  have hl (i j : Fin n) : l.val i j = if b i = b j then h.val.val i j else 0 :=
    blockDiagonalPart_apply e' p i j
  let r := refineBlockLabels γ b
  obtain ⟨k, a, er, hlabel⟩ := exists_blockCoordinates r
  have hlr : l ∈ (blockDiagonalGL er).range := by
    apply (mem_blockDiagonalGL_range_iff er _).2
    rw [hlabel]
    intro i j hij
    rw [hl]
    by_cases he : b i = b j
    · rw [if_pos he]
      exact (mem_blockDiagonalGL_range_iff e _).1 h.2.1 i j
        (fun hg => hij (refineBlockLabels_eq_iff.mpr ⟨hg, he⟩))
    · rw [if_neg he]
  have hincl {x : GL (Fin n) K} (hx : x ∈ (blockDiagonalGL er).range) : x ∈ H := by
    have hz := (mem_blockDiagonalGL_range_iff er x).1 hx
    rw [hlabel] at hz
    refine ⟨(mem_blockDiagonalGL_range_iff e _).2 ?_, ?_⟩
    · exact fun i j hij => hz i j (fun he => hij (refineBlockLabels_eq_iff.mp he).1)
    · exact fun {i j} hij => hz i j (fun he => hij.ne (refineBlockLabels_eq_iff.mp he).2.symm)
  obtain ⟨c, k₁, k₂, hk₁, hk₁', hk₂, hk₂', hc⟩ := exists_localBlockCartan er hlr
  let lH : H := ⟨l, hincl hlr⟩
  let u := lH⁻¹ * h
  have hu : u.val ∈ blockUnipotentRadical K b := blockDiagonalPart_inv_mul_mem_radical e' p
  obtain ⟨s, hs⟩ := exists_localDiagPow_conj_integral_of_radical b hu
  let t := leviBlockParabolicDiagonal (K := K) e b s
  refine ⟨c, fun {D} _ χ hχ => ?_⟩
  have hχu : χ u = 1 := by
    have ht : χ (t * u * t⁻¹) = 1 := hχ _ hs
    have he : u = t⁻¹ * (t * u * t⁻¹) * t := by group
    rw [he, map_mul, map_mul, ht, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have hlH : lH = (⟨k₁, hincl hk₁⟩ : H) * leviBlockParabolicDiagonal e b c *
      ⟨k₂, hincl hk₂⟩ :=
    Subtype.ext hc
  have hh : h = lH * u := (mul_inv_cancel_left lH h).symm
  rw [hh, map_mul, hχu, mul_one, hlH, map_mul, map_mul, hχ (⟨k₁, hincl hk₁⟩ : H) hk₁', hχ (⟨k₂, hincl hk₂⟩ : H) hk₂', one_mul, mul_one]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_diagPow_eq_of_integral_trivial
