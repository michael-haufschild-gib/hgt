import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.IntegerLattice

/-! The cardinality of a quotient of local integers by a principal ideal
is multiplicative in the nonzero generator. -/

namespace GroundTheory.ProfCoh

open GroundTheory.LocalField ValuativeRel

section Integers

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem card_quotient_span_pow {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ) :
    Nat.card (𝒪[K] ⧸ Ideal.span {π ^ n}) = Nat.card 𝓀[K] ^ n := by
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq, ← Submodule.cardQuot_apply,
    cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field 𝒪[K]), Submodule.cardQuot_apply]
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem card_quotient_span_eq_one_of_isUnit {a : 𝒪[K]} (ha : IsUnit a) :
    Nat.card (𝒪[K] ⧸ Ideal.span {a}) = 1 := by
  rw [Ideal.span_singleton_eq_top.2 ha]
  have : Subsingleton (𝒪[K] ⧸ (⊤ : Ideal 𝒪[K])) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact Nat.card_unique

theorem card_quotient_span_mul {a b : 𝒪[K]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {a * b}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {a}) * Nat.card (𝒪[K] ⧸ Ideal.span {b}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  obtain ⟨j, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  have key : ∀ (v : 𝒪[K]ˣ) (n : ℕ), Ideal.span {(v : 𝒪[K]) * π ^ n} = Ideal.span {π ^ n} :=
    fun v n => Ideal.span_singleton_mul_left_unit v.isUnit _
  have hab : (u : 𝒪[K]) * π ^ i * ((w : 𝒪[K]) * π ^ j) =
      ((u * w : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (i + j) := by
    push_cast
    ring
  rw [hab, key, key, key, card_quotient_span_pow hπ, card_quotient_span_pow hπ,
    card_quotient_span_pow hπ, pow_add]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem natCast_integer_ne_zero {m : ℕ} (hm : (m : K) ≠ 0) : (m : 𝒪[K]) ≠ 0 := by
  intro h
  apply hm
  have := congrArg (fun x : 𝒪[K] => (x : K)) h
  simpa using this

theorem card_quotient_span_natCast_mul {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {((m * n : ℕ) : 𝒪[K])}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) * Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) := by
  rw [Nat.cast_mul]
  exact card_quotient_span_mul (natCast_integer_ne_zero hm) (natCast_integer_ne_zero hn)

theorem card_quotient_span_natCast_pow {m : ℕ} (hm : (m : K) ≠ 0) (d : ℕ) :
    Nat.card (𝒪[K] ⧸ Ideal.span {((m ^ d : ℕ) : 𝒪[K])}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_one]
    exact card_quotient_span_eq_one_of_isUnit isUnit_one
  | succ d ih =>
    have hmd : ((m ^ d : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ hm
    rw [pow_succ, card_quotient_span_natCast_mul hmd hm, ih, pow_succ]

theorem card_quotient_span_natCast_eq_one {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) = 1 := by
  apply card_quotient_span_eq_one_of_isUnit
  by_contra h
  apply hm
  rw [← map_natCast (IsLocalRing.residue 𝒪[K]), IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 h

end Integers

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.card_quotient_span_natCast_mul
