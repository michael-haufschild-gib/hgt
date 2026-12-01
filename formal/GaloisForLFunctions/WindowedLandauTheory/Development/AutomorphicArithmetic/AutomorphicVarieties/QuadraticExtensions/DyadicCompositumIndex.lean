import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicAbsoluteSubgroup
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Adjoining the full dyadic roots to the real dyadic compositum
changes its fixing subgroup by index at most two. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

def IsCompField (M : AbF) (e q d : ℕ) (E : Type) [Field E] [NumberField E] : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (j : E →ₐ[ℚ] CyclotomicField N ℚ) (ζ : CyclotomicField N ℚ),
    2 ^ (e + 2) ∣ N ∧ M.m ∣ N ∧ q ∣ N ∧ d ∣ N ∧ IsPrimitiveRoot ζ N ∧
    ∀ (τ : Gal(CyclotomicField N ℚ/ℚ)) (a : ℕ), τ ζ = ζ ^ a →
      ((∀ x : E, τ (j x) = j x) ↔
        (a ≡ 1 [MOD 2 ^ (e + 2)] ∨ a + 1 ≡ 0 [MOD 2 ^ (e + 2)]) ∧
        M.ker a ∧ jacobiSym (a : ℤ) q = 1 ∧ jacobiSym (a : ℤ) d = 1)

private theorem unit_mem_squares_iff_jacobi (m p a : ℕ) (hp : p.Prime) (hm : m = p)
    (u : (ZMod m)ˣ) (hu : (u : ZMod m) = a) :
    u ∈ (powMonoidHom 2 : (ZMod m)ˣ →* (ZMod m)ˣ).range ↔ jacobiSym (a : ℤ) p = 1 := by
  subst p
  letI : Fact m.Prime := ⟨hp⟩
  have hne : (((a : ℤ)) : ZMod m) ≠ 0 := by
    rw [Int.cast_natCast, ← hu]
    exact u.ne_zero
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff m hne,
    Int.cast_natCast, ← hu, MonoidHom.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by simp [pow_two]⟩
  · rintro ⟨r, hr⟩
    have hn : r ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by simpa using hr)
    refine ⟨Units.mk0 r hn, ?_⟩
    apply Units.ext
    simp [pow_two, hr]

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

private theorem galChar_coe_of_dvd (m N : ℕ) [NeZero m] [NeZero N] (hm : m ∣ N) (σ : G ℚ Ω) :
    (galChar Ω m σ : ZMod m) = ((galChar Ω N σ : ZMod N).val : ZMod m) := by
  rw [← unitsMap_galChar_of_dvd Ω m N hm σ]
  exact ZMod.cast_eq_val _

private theorem relIndex_ker_dvd_two_of_signs {G : Type*} [Group G] (m : ℕ)
    (f : G →* (ZMod m)ˣ) (H : Subgroup G) (h : ∀ g ∈ H, f g = 1 ∨ f g = -1) :
    (H ⊓ f.ker).relIndex H ∣ 2 := by
  have he : (H ⊓ f.ker).subgroupOf H = (f.comp H.subtype).ker := by
    ext g
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_inf, MonoidHom.mem_ker]
  rw [Subgroup.relIndex, he, Subgroup.index_ker]
  have hs : (f.comp H.subtype).range ≤ Subgroup.zpowers (-1 : (ZMod m)ˣ) := by
    rintro _ ⟨g, rfl⟩
    change f g.val ∈ _
    rcases h g.val g.2 with hg | hg
    · rw [hg]
      exact one_mem _
    · rw [hg]
      exact Subgroup.mem_zpowers _
  refine dvd_trans (Subgroup.card_dvd_of_le hs) ?_
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one (by simp)

theorem compositum_fixingSubgroup_index (M : AbF) (e q d : ℕ) (hq : q.Prime) (hd : d.Prime)
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (hE : IsCompField M e q d E) :
    let l := 2 ^ (e + 2)
    let U := abU Ω (base2 M q d) ⊓ (galChar Ω l).ker
    U ≤ galOf ℚ E Ω ∧ U.relIndex (galOf ℚ E Ω) ∣ 2 := by
  intro l U
  obtain ⟨N, hN, j, ζ, hlN, hMN, hqN, hdN, hζ, hfix⟩ := hE
  letI : NeZero N := hN
  letI : NeZero l := ⟨pow_ne_zero _ (by omega)⟩
  let S := galOf ℚ E Ω
  let f := galChar Ω l
  have hqm : (AbF.quad q).m = q := max_eq_left hq.one_lt.le
  have hdm : (AbF.quad d).m = d := max_eq_left hd.one_lt.le
  have hkey (σ : G ℚ Ω) :
      σ ∈ S ↔ (f σ = 1 ∨ f σ = -1) ∧
        σ ∈ abU Ω M ∧ σ ∈ abU Ω (AbF.quad q) ∧ σ ∈ abU Ω (AbF.quad d) := by
    let a := (galChar Ω N σ : ZMod N).val
    have hf : (f σ : ZMod l) = a := galChar_coe_of_dvd l N hlN σ
    have hone : f σ = 1 ↔ a ≡ 1 [MOD l] := by
      rw [Units.ext_iff, hf, Units.val_one]
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff a 1 l)
    have hneg : f σ = -1 ↔ a + 1 ≡ 0 [MOD l] := by
      rw [Units.ext_iff, hf, Units.val_neg, Units.val_one, eq_neg_iff_add_eq_zero]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        (ZMod.natCast_eq_natCast_iff (a + 1) 0 l)
    have hM : σ ∈ abU Ω M ↔ M.ker a := by
      have hm := galChar_coe_of_dvd M.m N hMN σ
      constructor
      · intro h
        exact ⟨galChar Ω M.m σ, h, hm⟩
      · rintro ⟨u, hu, he⟩
        change galChar Ω M.m σ ∈ M.H
        exact (Units.ext (he.trans hm.symm) : u = galChar Ω M.m σ) ▸ hu
    have hQ : σ ∈ abU Ω (AbF.quad q) ↔ jacobiSym (a : ℤ) q = 1 :=
      unit_mem_squares_iff_jacobi _ q a hq hqm _ (galChar_coe_of_dvd _ N (hqm.symm ▸ hqN) σ)
    have hD : σ ∈ abU Ω (AbF.quad d) ↔ jacobiSym (a : ℤ) d = 1 :=
      unit_mem_squares_iff_jacobi _ d a hd hdm _ (galChar_coe_of_dvd _ N (hdm.symm ▸ hdN) σ)
    change σ ∈ galOf ℚ E Ω ↔ _
    rw [mem_galOf_iff_cyclotomicExponent Ω E N j ζ hζ _ hfix, hone, hneg, hM, hQ, hD]
  have h4l : 4 ∣ l := pow_dvd_pow 2 (by omega : 2 ≤ e + 2)
  have h4 (σ : G ℚ Ω) (h : f σ = 1) : σ ∈ abU Ω (AbF.cyc 4) := by
    rw [abU_cyc]
    change galChar Ω 4 σ = 1
    rw [← unitsMap_galChar_of_dvd Ω 4 l h4l σ, show galChar Ω l σ = 1 from h, map_one]
  have hU : U = S ⊓ f.ker := by
    ext σ
    change σ ∈ abU Ω (base2 M q d) ⊓ f.ker ↔ σ ∈ S ⊓ f.ker
    simp only [base2, withI, abU_sup, Subgroup.mem_inf, MonoidHom.mem_ker, hkey]
    constructor
    · rintro ⟨⟨⟨⟨hM, -⟩, hq⟩, hd⟩, h⟩
      exact ⟨⟨Or.inl h, hM, hq, hd⟩, h⟩
    · rintro ⟨⟨-, hM, hq, hd⟩, h⟩
      exact ⟨⟨⟨⟨hM, h4 _ h⟩, hq⟩, hd⟩, h⟩
  change U ≤ S ∧ U.relIndex S ∣ 2
  rw [hU]
  exact ⟨inf_le_left, relIndex_ker_dvd_two_of_signs l f S fun σ hσ => ((hkey σ).mp hσ).1⟩

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.compositum_fixingSubgroup_index
