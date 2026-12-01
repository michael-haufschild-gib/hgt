import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTowerLevels
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-! Over a field containing the first roots of unity, each cyclotomic
prime-power level has prime-power degree. Automorphisms act through
units reducing to one on the first roots. -/

noncomputable section

open NumberField

namespace UpperTheory.V

def IsLayer (l j : ℕ) (L L' : Type) [Field L] [Field L'] [Algebra L L'] : Prop :=
  (∃ k : ℕ, IsCyclotomicExtension {l ^ k} L L') ∧ Module.finrank L L' = l ^ j

namespace Kum

private theorem card_unitsMap_ker_primePow (l k : ℕ) [Fact l.Prime] :
    let h : l ∣ l ^ (k + 1) := dvd_pow_self l (Nat.succ_ne_zero k)
    Nat.card (ZMod.unitsMap h).ker = l ^ k := by
  intro h
  have hp : l.Prime := Fact.out
  letI : NeZero l := ⟨hp.ne_zero⟩
  letI : NeZero (l ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let r := ZMod.unitsMap h
  have hidx : r.ker.index = l - 1 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective h),
      Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hcard := Subgroup.card_mul_index r.ker
  rw [hidx, Nat.card_eq_fintype_card (α := (ZMod (l ^ (k + 1)))ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp k] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hcard

private theorem card_aut_dvd_primePow_of_roots
    (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (l n : ℕ) [Fact l.Prime]
    [IsCyclotomicExtension {l ^ n} F E] (hF : ∃ ζ : F, IsPrimitiveRoot ζ l) :
    Nat.card Gal(E/F) ∣ l ^ n := by
  have hp : l.Prime := Fact.out
  letI : NeZero l := ⟨hp.ne_zero⟩
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨μ, hμ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot F E (Set.mem_singleton (l ^ n)) (pow_ne_zero _ hp.ne_zero)
  let f := hμ.autToPow F
  have hcard : Nat.card Gal(E/F) = Nat.card f.range :=
    Nat.card_congr (MonoidHom.ofInjective (hμ.autToPow_injective F)).toEquiv
  rw [hcard]
  rcases n with _ | k
  · have e : Nat.card (ZMod (l ^ 0))ˣ = 1 := by
      change Nat.card (ZMod 1)ˣ = 1
      exact Nat.card_unique
    exact (Subgroup.card_subgroup_dvd_card f.range).trans (e.symm ▸ one_dvd (l ^ 0))
  · let h : l ∣ l ^ (k + 1) := dvd_pow_self l (Nat.succ_ne_zero k)
    let r := ZMod.unitsMap h
    have hle : f.range ≤ r.ker := by
      rintro _ ⟨σ, rfl⟩
      let η := μ ^ l ^ k
      have hη : IsPrimitiveRoot η l := hμ.pow (pow_pos hp.pos _) (pow_succ l k)
      obtain ⟨ζ, hζ⟩ := hF
      have hζ' := hζ.map_of_injective (algebraMap F E).injective
      obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one hη.pow_eq_one
      have hfix : σ η = η := by
        rw [← hi, map_pow, AlgEquiv.commutes]
      have hσ : σ μ = μ ^ (f σ : ZMod (l ^ (k + 1))).val :=
        (IsPrimitiveRoot.autToPow_spec F hμ σ).symm
      have hpower : η ^ (f σ : ZMod (l ^ (k + 1))).val = η ^ 1 := by
        calc
          _ = σ η := by
            dsimp only [η]
            rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
          _ = _ := hfix.trans (pow_one _).symm
      have hmod := (hη.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq.mp hpower
      rw [← hη.eq_orderOf] at hmod
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change ZMod.cast (R := ZMod l) (f σ : ZMod (l ^ (k + 1))) = 1
      rw [ZMod.cast_eq_val]
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    calc
      Nat.card f.range ∣ Nat.card r.ker := Subgroup.card_dvd_of_le hle
      _ = l ^ k := card_unitsMap_ker_primePow l k
      _ ∣ l ^ (k + 1) := pow_dvd_pow l (Nat.le_succ k)

theorem exists_isLayer_fn_of_hasRoot
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l n : ℕ) [Fact l.Prime] (hF : ∃ ζ : F, IsPrimitiveRoot ζ l) :
    ∃ m, m ≤ n ∧ IsLayer l m F (Fn F Ω l n) := by
  have hp : l.Prime := Fact.out
  letI : IsCyclotomicExtension {l ^ n} F (Fn F Ω l n) := (fnCyc F Ω l n).1
  letI : NeZero ((l ^ n : ℕ) : F) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
  letI : FiniteDimensional F (Fn F Ω l n) := IsCyclotomicExtension.finiteDimensional {l ^ n} F _
  letI : IsGalois F (Fn F Ω l n) := IsCyclotomicExtension.isGalois {l ^ n} F _
  have h := card_aut_dvd_primePow_of_roots F (Fn F Ω l n) l n hF
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow hp).mp h
  refine ⟨m, hm, ⟨n, inferInstance⟩, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, he]

end Kum
end UpperTheory.V

#print axioms UpperTheory.V.Kum.exists_isLayer_fn_of_hasRoot
