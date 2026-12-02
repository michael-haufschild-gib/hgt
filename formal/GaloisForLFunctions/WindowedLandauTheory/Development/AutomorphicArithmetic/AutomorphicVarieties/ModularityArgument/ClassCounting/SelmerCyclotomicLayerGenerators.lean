import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PrincipalPadicUnit
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerOrderCountStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerGenerator

/-! The principal unit one plus the maximal root power selects a generator of each finite cyclotomic layer. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Tower UpperTheory.V.Kum UpperTheory.V.FW UpperTheory.V.PropA

namespace UpperTheory.V.ZK

/-- The exact depth of the prime-power roots of unity, including the dyadic condition. -/
def TopRoot (l c : ℕ) (L : Type) [Field L] : Prop :=
  1 ≤ c ∧ (l = 2 → 2 ≤ c) ∧ (∃ z : L, IsPrimitiveRoot z (l ^ c)) ∧
    ¬∃ z : L, IsPrimitiveRoot z (l ^ (c + 1))

theorem exists_selmer_cyclotomic_layer
    (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (l c ν : ℕ) [Fact l.Prime] (hTop : TopRoot l c L) (hcν : c ≤ ν) :
    ∃ (ζ : (𝓞 (Fn L Ω l ν))ˣ) (γ : Fn L Ω l ν ≃ₐ[L] Fn L Ω l ν),
      Lay l c ν ζ γ ∧ ∃ g : G L Ω,
        (∀ z : Fn L Ω l ν, algebraMap (Fn L Ω l ν) Ω (γ z) = g (algebraMap (Fn L Ω l ν) Ω z)) ∧
        (cycMod (F := L) (Ω := Ω) l ν g : ZMod (l ^ ν)) = 1 + (l : ZMod (l ^ ν)) ^ c := by
  obtain ⟨hc, hc₂, hroot, hnext⟩ := hTop
  obtain ⟨m, rfl⟩ : ∃ m, ν = c + m := ⟨ν - c, by omega⟩
  have hl : l.Prime := Fact.out
  have hcmax : cZero l L = c := by
    have h₁ := (exists_primitiveRoot_iff_le_cZero l L c).mp hroot
    have h₂ : ¬ c + 1 ≤ cZero l L := fun h =>
      hnext ((exists_primitiveRoot_iff_le_cZero l L (c + 1)).mpr h)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h₂)) h₁
  have hμ : HasMuQ l L := by
    apply (hasMuQ_iff_le_cZero l L).mpr
    rw [hcmax, ee]
    split_ifs with h
    · exact hc₂ h
    · exact hc
  obtain ⟨g₀, hg₀range, hg₀, -⟩ := exists_cycZ_generator L Ω l hμ
  rw [hcmax] at hg₀
  obtain ⟨u, hu⟩ := exists_principalPadicUnit l c hc
  have hlevel : IsLevel l (u : ℤ_[l]) c := by
    refine ⟨?_, hc, hc₂⟩
    rw [hu, add_sub_cancel_left, vl, (PadicInt.irreducible_p (p := l)).addVal_pow]
  have hu' : u ∈ (redU l c).ker := by
    rw [mem_ker_redU_iff, hlevel.1]
  have hrange : (redU l c).ker ≤ (cycZ L Ω l).range := by
    rw [hg₀range]
    exact ker_redU_le_closed_of_exact_depth (Subgroup.isClosed_topologicalClosure _)
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) hg₀
  obtain ⟨g, hg⟩ := hrange hu'
  have hgLevel : IsLevel l (cycZ L Ω l g : ℤ_[l]) c := by
    rw [hg]
    exact hlevel
  let F := Fn L Ω l (c + m)
  let N := l ^ (c + m)
  have hN : 0 < N := pow_pos hl.pos _
  letI : NeZero N := ⟨hN.ne'⟩
  letI : IsCyclotomicExtension {N} L F := (fnCyc L Ω l (c + m)).1
  letI : IsGalois L F := IsCyclotomicExtension.isGalois {N} L F
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  let r := AlgEquiv.restrictNormalHom F (F := L) (K₁ := Ω)
  let γ := r g
  let z := IsCyclotomicExtension.zeta N L F
  have hz : IsPrimitiveRoot z N := IsCyclotomicExtension.zeta_spec N L F
  let zO : 𝓞 F := hz.toInteger
  let ζ := (hz.toInteger_isPrimitiveRoot.isUnit hN.ne').unit
  have hζ : IsPrimitiveRoot ζ N := IsPrimitiveRoot.coe_units_iff.1 (by
    rw [IsUnit.unit_spec]
    exact hz.toInteger_isPrimitiveRoot)
  have hcomm (x : F) : algebraMap F Ω (γ x) = g (algebraMap F Ω x) :=
    AlgEquiv.restrictNormal_commutes g F x
  have hred : (cycMod (F := L) (Ω := Ω) l (c + m) g : ZMod N) = 1 + (l : ZMod N) ^ c := by
    change PadicInt.toZModPow (c + m) (cycZ L Ω l g : ℤ_[l]) = _
    rw [hg, hu]
    simp
  have hact : γ z = z ^ (1 + l ^ c) := by
    apply (algebraMap F Ω).injective
    rw [hcomm, map_pow]
    have hp : (algebraMap F Ω z) ^ N = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    have h := cyclotomicCharacter.spec l g.toRingEquiv _ hp
    change g (algebraMap F Ω z) =
      (algebraMap F Ω z) ^ (cycMod (F := L) (Ω := Ω) l (c + m) g : ZMod N).val at h
    rw [hred, show (1 + (l : ZMod N) ^ c) = ((1 + l ^ c : ℕ) : ZMod N) by push_cast; rfl,
      ZMod.val_natCast, ← pow_eq_pow_mod _ hp] at h
    exact h
  have hgpow : (cycMod (F := L) (Ω := Ω) l (c + m)).range =
      Subgroup.zpowers (cycMod (F := L) (Ω := Ω) l (c + m) g) :=
    (cycMod_range_of_exact_depth hroot hgLevel m).trans (finite_congruence_eq_zpowers hgLevel m)
  have hker : r.ker = (cycMod (F := L) (Ω := Ω) l (c + m)).ker :=
    (IntermediateField.restrictNormalHom_ker F).trans (cyclotomicFixingSubgroup_eq_ker_cycMod L Ω l (c + m))
  have hgen (σ : Gal(F/L)) : σ ∈ Subgroup.zpowers γ := by
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := F) (E := Ω) σ
    have ht : cycMod (F := L) (Ω := Ω) l (c + m) t ∈
        Subgroup.zpowers (cycMod (F := L) (Ω := Ω) l (c + m) g) := hgpow ▸ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp ht
    refine Subgroup.mem_zpowers_iff.mpr ⟨i, ?_⟩
    have hk : g ^ i * t⁻¹ ∈ r.ker := by
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
    rw [MonoidHom.mem_ker, map_mul, map_zpow, map_inv] at hk
    exact mul_inv_eq_one.mp hk
  have hord : orderOf γ = l ^ m := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers γ = ⊤ from eq_top_iff.mpr fun x _ => hgen x,
      Subgroup.card_top, IsGalois.card_aut_eq_finrank]
    exact (cyclotomicLayer_isLayer_at_depth hroot hgLevel m).2
  refine ⟨ζ, γ, ⟨inferInstance, hζ, hgen, hact, ?_, hc, hc₂, hcν⟩, g, hcomm, hred⟩
  simpa only [Nat.add_sub_cancel_left] using hord

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.exists_selmer_cyclotomic_layer
