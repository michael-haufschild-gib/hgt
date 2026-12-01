import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.CMQuadraticHasseNorm
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CMClassGroupLocalNorm
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.ClassGroupInvolutionNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePrimeHilbertFields
import Mathlib.Tactic.Ring

/-! For a CM field unramified over its real subfield at finite places,
a totally positive principal product of an ideal and its conjugate
forces its ideal class into the image of one minus conjugation. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions GlobalTheory.Reciprocity
open InfinitePlace.Completion
open scoped nonZeroDivisors NumberField.LiesOver

namespace UpperTheory.V.FW

open IdeleGroup

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

local notation "F" => maximalRealSubfield L
local notation "c" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)
local notation "ce" => RingOfIntegers.mapRingEquiv c

private theorem cm_diag_positive (x : Fˣ) (hpos : ∀ φ : L →+* ℂ, 0 < (φ (algebraMap F L x.val)).re)
    (v : InfinitePlace F) :
    0 < extensionEmbeddingOfIsReal (IsTotallyReal.isReal v) (infiniteProj v (diagonal F x)).val := by
  rw [coe_infiniteProj_diagonal]
  let hv := IsTotallyReal.isReal v
  change 0 < extensionEmbeddingOfIsReal hv (↑(WithAbs.toAbs v.val x.val) : v.Completion)
  rw [extensionEmbeddingOfIsReal_coe]
  change 0 < InfinitePlace.embedding_of_isReal hv x.val
  obtain ⟨w, h⟩ := InfinitePlace.comap_surjective (K := L) v
  letI : w.val.LiesOver v.val := ⟨congrArg (fun v : InfinitePlace F => v.val) h⟩
  have hp := hpos w.embedding
  rcases InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq w v with e | e
  · have hEq := congrArg (fun f => (f x.val).re) e
    simp only [RingHom.coe_comp, Function.comp_apply] at hEq
    rw [hEq, ← InfinitePlace.embedding_of_isReal_apply hv, Complex.ofReal_re] at hp
    exact hp
  · have hEq := congrArg (fun f => (f x.val).re) e
    simp only [RingHom.coe_comp, Function.comp_apply, ComplexEmbedding.conjugate_coe_eq,
      Complex.conj_re] at hEq
    rw [hEq, ← InfinitePlace.embedding_of_isReal_apply hv, Complex.ofReal_re] at hp
    exact hp

private def principal (b : 𝓞 L) (hb : b ≠ 0) : (Ideal (𝓞 L))⁰ :=
  ⟨Ideal.span {b}, mem_nonZeroDivisors_of_ne_zero (by simpa using hb)⟩

private theorem mk0_principal_eq_one (b : 𝓞 L) (hb : b ≠ 0) :
    ClassGroup.mk0 (principal L b hb) = 1 :=
  (ClassGroup.mk0_eq_one_iff _).2 ⟨⟨b, rfl⟩⟩

private theorem principal_mul_conjugate (b : 𝓞 L) (hb : b ≠ 0) :
    (principal L b hb * ClassGroup.mapNonzeroIdeal ce (principal L b hb)).val =
      Ideal.span {b * ce b} := by
  change Ideal.span {b} * (Ideal.span {b}).map ce = Ideal.span {b * ce b}
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]

theorem hasse (a : 𝓞 L) (I : (Ideal (𝓞 L))⁰)
    (hU : UnrFin L) (ha : c (a : L) = a) (hpos : ∀ φ : L →+* ℂ, 0 < (φ (a : L)).re)
    (hI : (I * ClassGroup.mapNonzeroIdeal ce I).val = Ideal.span {a}) :
    ClassGroup.mk0 I ∈ (MonoidHom.id _ / (ClassGroup.mulEquiv ce).toMonoidHom).range := by
  letI : IsAbelianGalois F L := IsAbelianGalois.of_isCyclic F L
  letI : CommGroup Gal(L/F) := IsCyclic.commGroup
  letI : Fintype Gal(L/F) := Fintype.ofFinite _
  have ha₀ : a ≠ 0 := by
    intro hz
    have h := nonZeroDivisors.ne_zero (I * ClassGroup.mapNonzeroIdeal ce I).2
    rw [hI, hz] at h
    exact h (by simp)
  have haL : (a : L) ≠ 0 := by simpa using ha₀
  have hm : (a : L) ∈ F := (IsCMField.complexConj_eq_self_iff L _).mp ha
  have hx : (⟨(a : L), hm⟩ : F) ≠ 0 := fun h => haL (congrArg Subtype.val h)
  let x : Fˣ := Units.mk0 _ hx
  have hax : (a : L) = algebraMap F L x.val := rfl
  have hUnr (v : HeightOneSpectrum (𝓞 F)) : IsUnramifiedPrime F L Gal(L/F) v := by
    obtain ⟨w⟩ := exists_finitePlace_above (K := F) (L := L) v
    exact isUnramifiedPrime_of_ramificationIdx_eq_one v w.val (hU w.val)
  obtain ⟨β, hβ⟩ := exists_norm_of_unramified_quadratic_local_conditions hUnr x
    (divides_ord_of_ideal_mul_conj L x a I hax hI) (cm_diag_positive L x (by simpa only [← hax] using hpos))
  have hβ' : (β : L) * c β = a := by
    change (β : L) * IsCMField.complexConj L (β : L) = (a : L)
    rw [← cm_norm_eq_mul_conj, hax]
    exact congrArg (fun u : Fˣ => algebraMap F L u.val) hβ
  obtain ⟨b, d, hd, hbd⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (β : L)
  have hd₀ := nonZeroDivisors.ne_zero hd
  have hdL : (d : L) ≠ 0 := by simpa using hd₀
  have hb : (b : L) = d * β := by
    rw [← hbd]
    exact (mul_div_cancel₀ _ hdL).symm
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h] at hb
    exact mul_ne_zero hdL β.ne_zero (by simpa using hb.symm)
  have key : d * ce d * a = b * ce b := by
    apply Subtype.ext
    change (d : L) * c d * a = (b : L) * c b
    rw [hb, map_mul, ← hβ']
    ring
  have e : (principal L d hd₀ * I) * ClassGroup.mapNonzeroIdeal ce (principal L d hd₀ * I) =
      principal L b hb₀ * ClassGroup.mapNonzeroIdeal ce (principal L b hb₀) := by
    apply Subtype.ext
    rw [map_mul, mul_mul_mul_comm, Submonoid.coe_mul, hI, principal_mul_conjugate,
      principal_mul_conjugate, Ideal.span_singleton_mul_span_singleton, key]
  have h := classGroup_div_mem_of_mul_conj_eq c _ _ (IsCMField.complexConj_apply_apply L) e
  rwa [map_mul, mk0_principal_eq_one, mk0_principal_eq_one, one_mul, div_one] at h

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.hasse
