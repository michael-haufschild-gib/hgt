import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicClassDivisors
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Reduction preserves prime-power roots of unity and cyclic characters test residue powers. -/

noncomputable section

open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK

namespace LateralTheory.Q.SFewOfCut

theorem exists_index (G : Type) [CommGroup G] [Finite G] [IsCyclic G] (q : ℕ) (hq : q ∣ Nat.card G) :
    ∃ v : G →* Cq q, ∀ u, v u = 1 → ∃ s, u = s ^ q := by
  let e : Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv inferInstance
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  refine ⟨(AddMonoidHom.toMultiplicative (ZMod.castHom hq (ZMod q)).toAddMonoidHom).comp e.symm.toMonoidHom, ?_⟩
  intro u hu
  obtain ⟨x, rfl⟩ := e.surjective u
  have h1 : ZMod.castHom hq (ZMod q) (Multiplicative.toAdd x) = 0 := by
    simpa using congrArg Multiplicative.toAdd hu
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (Multiplicative.toAdd x)
  rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨m, rfl⟩ := h1
  refine ⟨e (Multiplicative.ofAdd (m : ZMod _)), ?_⟩
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, hn, ofAdd_toAdd]

theorem prim_map {R k : Type} [CommRing R] [IsDomain R] [Field k] (r : R →+* k) (l ν : ℕ) (hl : l.Prime)
    (hν : 1 ≤ ν) (hr : r l ≠ 0) (ζ : Rˣ) (hζ : IsPrimitiveRoot ζ (l ^ ν)) :
    IsPrimitiveRoot (Units.map (r : R →* k) ζ) (l ^ ν) := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have h1 : Units.map (r : R →* k) ζ ^ l ^ (n + 1) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : ¬ Units.map (r : R →* k) ζ ^ l ^ n = 1 := by
    intro h
    have h3 : IsPrimitiveRoot ((ζ : R) ^ l ^ n) l :=
      (IsPrimitiveRoot.coe_units_iff.2 hζ).pow (pow_pos hl.pos _) (pow_succ l n)
    have h4 := congrArg r (h3.geom_sum_eq_zero hl.one_lt)
    have h5 : r ((ζ : R) ^ l ^ n) = 1 := by simpa using congrArg Units.val h
    rw [map_sum] at h4
    simp only [map_pow r ((ζ : R) ^ l ^ n), h5] at h4
    apply hr
    simpa using h4
  rw [← orderOf_eq_prime_pow h2 h1]
  exact IsPrimitiveRoot.orderOf _

section Res

variable {F : Type} [Field F] {k : Type} [Field k] {r : 𝓞 F →+* k}

theorem res_one : Res r 1 1 := ⟨1, 1, by simp, by simp, by simp⟩

theorem res_mul {α β : Fˣ} {u w : kˣ} (h : Res r α u) (h' : Res r β w) : Res r (α * β) (u * w) := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  obtain ⟨a', b', hb', h1', h2'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · have e1 : ((b * b' : 𝓞 F) : F) = (b : F) * (b' : F) := rfl
    have e2 : ((a * a' : 𝓞 F) : F) = (a : F) * (a' : F) := rfl
    rw [e1, e2, ← h1, ← h1', Units.val_mul]; ring
  · rw [map_mul, map_mul, h2, h2', Units.val_mul]; ring

theorem res_inv {α : Fˣ} {u : kˣ} (h : Res r α u) : Res r α⁻¹ u⁻¹ := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  refine ⟨b, a, by rw [h2]; exact mul_ne_zero u.ne_zero hb, ?_, ?_⟩
  · rw [← h1, Units.inv_mul_cancel_left]
  · rw [h2, Units.inv_mul_cancel_left]

theorem res_pow {α : Fˣ} {u : kˣ} (h : Res r α u) (n : ℕ) : Res r (α ^ n) (u ^ n) := by
  induction n with
  | zero => simpa using res_one
  | succ n ih => rw [pow_succ, pow_succ]; exact res_mul ih h

end Res

end LateralTheory.Q.SFewOfCut

#print axioms LateralTheory.Q.SFewOfCut.prim_map

end
