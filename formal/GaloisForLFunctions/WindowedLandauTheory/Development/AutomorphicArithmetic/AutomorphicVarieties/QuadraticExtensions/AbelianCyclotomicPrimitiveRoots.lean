import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicComposita

/-! When the defining subgroup acts trivially modulo a divisor of
the conductor, the abelian field contains a primitive root for that
divisor. -/

noncomputable section

open NumberField

namespace UpperTheory.V.Two

theorem exists_primitiveRoot_of_hasMu (l : ℕ) (A : AbF) (L : Type) [Field L] [NumberField L] (hA : A.HasMu l)
    (hL : IsAbField A L) : ∃ ζ : L, IsPrimitiveRoot ζ l := by
  obtain ⟨N, hN, j, ζ, h1, h2, h3⟩ := hL
  letI : NeZero N := hN
  obtain ⟨hl, hker⟩ := hA
  obtain ⟨k, hk⟩ := hl.trans h1
  haveI : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne⟩
  haveI : IsGalois ℚ (CyclotomicField N ℚ) :=
    @IsCyclotomicExtension.isGalois {N} ℚ _ _ _ _ (CyclotomicField.isCyclotomicExtension N ℚ)
  have hη : IsPrimitiveRoot (ζ ^ k) l := h2.pow (NeZero.pos N) (by rw [hk, mul_comm])
  have key : ∀ b : ℕ, (ζ ^ k) ^ b = (ζ ^ k) ^ (b % l) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b l]
    rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, mul_one]
  have hmem : ζ ^ k ∈ j.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup j.fieldRange, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    have hfix : ∀ x : L, τ (j x) = j x := fun x => hτ _ ⟨x, rfl⟩
    have hτN : (τ ζ) ^ N = 1 := by rw [← map_pow, h2.pow_eq_one, map_one]
    obtain ⟨a, -, ha⟩ := h2.eq_pow_of_pow_eq_one hτN
    have hmod : a ≡ 1 [MOD l] := hker a ((h3 τ a ha.symm).1 hfix)
    have hpow : (ζ ^ k) ^ a = (ζ ^ k) ^ 1 := by
      rw [key a, key 1, show a % l = 1 % l from hmod]
    rw [map_pow, ← ha, ← pow_mul, mul_comm, pow_mul, hpow, pow_one]
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, IsPrimitiveRoot.of_map_of_injective (f := (j : L →+* CyclotomicField N ℚ)) ?_ j.toRingHom.injective⟩
  rw [show (j : L →+* CyclotomicField N ℚ) x = ζ ^ k from hx]
  exact hη


private theorem ker_sup_factor {A B : AbF} {a : ℕ} (h : (A.sup B).ker a) :
    A.ker a ∧ B.ker a := by
  obtain ⟨u, ⟨hu₁, hu₂⟩, e⟩ := h
  have hcast {m n : ℕ} (hmn : m ∣ n) (v : (ZMod n)ˣ) (hv : (v : ZMod n) = (a : ZMod n)) :
      (ZMod.unitsMap hmn v : ZMod m) = a := by
    rw [ZMod.unitsMap_def, Units.coe_map]
    change ZMod.castHom hmn (ZMod m) (v : ZMod n) = a
    rw [hv, map_natCast]
  exact ⟨⟨_, hu₁, hcast _ _ e⟩, ⟨_, hu₂, hcast _ _ e⟩⟩

private theorem hasMu_sup_left {A : AbF} (B : AbF) {l : ℕ} (h : A.HasMu l) :
    (A.sup B).HasMu l :=
  ⟨dvd_mul_of_dvd_left h.1 _, fun a ha => h.2 a (ker_sup_factor ha).1⟩

theorem hasMu_withI (M : AbF) : (withI M).HasMu 4 := by
  refine ⟨?_, fun a ha => ?_⟩
  · change 4 ∣ M.m * 4
    exact dvd_mul_left _ _
  obtain ⟨u, hu, he⟩ := (ker_sup_factor ha).2
  have hu' : u = 1 := Subgroup.mem_bot.mp hu
  apply (ZMod.natCast_eq_natCast_iff a 1 4).mp
  have hOne : (u : ZMod (AbF.cyc 4).m) = ((1 : ℕ) : ZMod (AbF.cyc 4).m) := by
    rw [hu', Units.val_one, Nat.cast_one]
  exact he.symm.trans hOne

theorem hasMu_base2 (M : AbF) (q d : ℕ) : (base2 M q d).HasMu 4 :=
  hasMu_sup_left _ (hasMu_sup_left _ (hasMu_withI M))

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.exists_primitiveRoot_of_hasMu
