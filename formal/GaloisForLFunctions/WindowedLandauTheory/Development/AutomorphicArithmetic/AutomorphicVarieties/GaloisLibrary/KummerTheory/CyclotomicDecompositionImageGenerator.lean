import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalCyclotomicInertiaImage
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicImageGenerator

/-! Above the cyclotomic prime, the image of the decomposition
group is nontrivial. Its unit of least positive depth generates the
image when the base contains the initial roots of unity. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Tower UpperTheory.V.PropA UpperTheory.V.FW

namespace UpperTheory.V.Kum

private theorem exists_rational_unit_infinite_order (l : ℕ) [Fact l.Prime] :
    ∃ u : ℤ_[l]ˣ, ∀ n : ℕ, 0 < n → u ^ n ≠ 1 := by
  have hp : l.Prime := Fact.out
  have hu : IsUnit (1 + (l : ℤ_[l])) := by
    rw [← sub_neg_eq_add]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun h =>
      PadicInt.irreducible_p.not_isUnit ((IsUnit.neg_iff _).1 h)
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, fun n hn h => ?_⟩
  have he : (((1 + l) ^ n : ℕ) : ℤ_[l]) = ((1 : ℕ) : ℤ_[l]) := by
    push_cast
    rw [← hu, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  have e := Nat.cast_injective he
  exact (Nat.one_lt_pow hn.ne' (by have := hp.pos; omega)).ne' e

theorem exists_mem_Dec_cycZ_infinite_order
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω)
    (hA : A.valuation (l : Ω) < 1) :
    ∃ g ∈ Dec (F := F) A, ¬ IsOfFinOrder (cycZ F Ω l g) := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  letI : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  letI : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨u, hu⟩ := exists_rational_unit_infinite_order l
  obtain ⟨σ, hσ, he⟩ := exists_inertia_cycZ_rat Ω l A hA u
  let E := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  letI : FiniteDimensional ℚ E :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)).toLinearEquiv.finiteDimensional
  letI : Finite (G ℚ Ω ⧸ E.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ E.fixingSubgroup_isOpen
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := E.fixingSubgroup)) σ
  let g : G F Ω := AlgEquiv.ofRingEquiv (f := (σ ^ n).toRingEquiv) fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem _ ⟨x, rfl⟩
  have hg : σ ^ n ∈ Dec (F := ℚ) A := (Dec (F := ℚ) A).pow_mem (Ine_le_Dec A hσ) n
  refine ⟨g, hg, ?_⟩
  intro h
  obtain ⟨k, hk, hkpow⟩ := h.exists_pow_eq_one
  change cycZ ℚ Ω l (σ ^ n) ^ k = 1 at hkpow
  rw [map_pow, he, ← pow_mul] at hkpow
  exact hu (n * k) (Nat.mul_pos hn hk) hkpow

theorem exists_Dec_cycZ_generator
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) (A : ValuationSubring Ω)
    (hA : A.valuation (l : Ω) < 1) :
    ∃ (g : Dec (F := F) A) (c : ℕ),
      ((cycZ F Ω l).comp (Dec (F := F) A).subtype).range ≤
        (Subgroup.zpowers (cycZ F Ω l g.val)).topologicalClosure ∧
      IsLevel l (cycZ F Ω l g.val : ℤ_[l]) c := by
  let D := Dec (F := F) A
  let V := ((cycZ F Ω l).comp D.subtype).range
  have hver := cycZ_range_le_ker_redU l F Ω hF
  let depth (u : ℤ_[l]ˣ) := vl l ((u : ℤ_[l]) - 1)
  have htop (u : ℤ_[l]ˣ) : depth u = ⊤ ↔ u = 1 := by
    change IsDiscreteValuationRing.addVal ℤ_[l] ((u : ℤ_[l]) - 1) = ⊤ ↔ u = 1
    rw [IsDiscreteValuationRing.addVal_eq_top_iff, sub_eq_zero]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  have hE : ∃ c : ℕ, ∃ u ∈ V, depth u = c := by
    obtain ⟨g, hg, hginf⟩ := exists_mem_Dec_cycZ_infinite_order (F := F) l A hA
    have hgne : cycZ F Ω l g ≠ 1 := fun he => hginf (he.symm ▸ IsOfFinOrder.one)
    have hnt : depth (cycZ F Ω l g) ≠ ⊤ := fun h => hgne ((htop _).mp h)
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hnt
    exact ⟨c, cycZ F Ω l g, ⟨⟨g, hg⟩, rfl⟩, hc.symm⟩
  classical
  let c := Nat.find hE
  obtain ⟨u, hu, hdepth⟩ := Nat.find_spec hE
  have hle : V ≤ (redU l c).ker := by
    intro u' hu'
    rw [mem_ker_redU_iff]
    change (c : ℕ∞) ≤ depth u'
    by_contra h
    have hfinite : depth u' ≠ ⊤ := fun e => h (e ▸ le_top)
    obtain ⟨c', he⟩ := ENat.ne_top_iff_exists.mp hfinite
    rw [← he] at h
    have hlt : c' < c := by exact_mod_cast (lt_of_not_ge h)
    exact Nat.find_min hE hlt ⟨u', hu', he.symm⟩
  obtain ⟨g, rfl⟩ := hu
  have hee : ee l ≤ c := by
    have hu' := (mem_ker_redU_iff _ _).mp (hver ⟨g.val, rfl⟩)
    change (ee l : ℕ∞) ≤ depth (((cycZ F Ω l).comp D.subtype) g) at hu'
    rw [hdepth] at hu'
    exact_mod_cast hu'
  have hc₁ : 1 ≤ c := by unfold ee at hee; split_ifs at hee <;> omega
  have hc₂ : l = 2 → 2 ≤ c := fun h => by simpa only [ee, h, if_pos] using hee
  have hlevel : IsLevel l (cycZ F Ω l g.val : ℤ_[l]) c := ⟨hdepth, hc₁, hc₂⟩
  refine ⟨g, c, hle.trans ?_, hlevel⟩
  exact ker_redU_le_closed_of_exact_depth (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) hlevel

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_mem_Dec_cycZ_infinite_order
#print axioms UpperTheory.V.Kum.exists_Dec_cycZ_generator
