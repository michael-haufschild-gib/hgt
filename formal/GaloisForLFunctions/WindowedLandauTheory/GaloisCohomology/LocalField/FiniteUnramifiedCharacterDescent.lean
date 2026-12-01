import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUnramifiedLevelTower
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A character trivial on a cyclotomic stabilizer descends to the corresponding finite unramified level. -/

namespace GroundTheory.ProfCoh

open _root_.IntermediateField GroundTheory.LocalField ValuativeRel

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (m : ℕ+) {n : ℕ} [NeZero n]

theorem exists_unramifiedLevel_character {ξ : Ω}
    (hξ : IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ (m : ℕ) - 1))
    (ψ : Gal(Ω/K) →* Multiplicative (ZMod n))
    (hψ : Function.Surjective ψ) (hfix : ∀ g : Gal(Ω/K), g ξ = ξ → ψ g = 1) :
    ∃ χ : Additive Gal(unramifiedLevel K Ω m/K) →+ ZMod n,
      Function.Surjective χ ∧
      ∀ g : Gal(Ω/K), χ (Additive.ofMul (AlgEquiv.restrictNormalHom (unramifiedLevel K Ω m) g)) =
        Multiplicative.toAdd (ψ g) := by
  let E := unramifiedLevel K Ω m
  obtain ⟨hE, hd⟩ := isUnramifiedSubextension_adjoin m.ne_zero hξ
  have hEq := eq_unramifiedLevel_of_isUnramifiedSubextension K Ω hE hd
  have hx : ξ ∈ E := by
    change ξ ∈ unramifiedLevel K Ω m
    rw [← hEq]
    exact mem_adjoin_simple_self K ξ
  let π := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) E
  have hπ : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective Ω
  have hker : π.ker ≤ ψ.ker := by
    intro g hg
    change ψ g = 1
    apply hfix
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1
      ((IntermediateField.restrictNormalHom_ker E) ▸ hg) ξ hx
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let φ := (QuotientGroup.lift π.ker ψ hker).comp e.symm.toMonoidHom
  have hφ (g : Gal(Ω/K)) : φ (π g) = ψ g := by
    have hg : e (QuotientGroup.mk g) = π g := rfl
    rw [← hg]
    simp [φ]
  let χ : Additive Gal(E/K) →+ ZMod n :=
    { toFun := fun g => Multiplicative.toAdd (φ g.toMul)
      map_zero' := by change Multiplicative.toAdd (φ 1) = 0; rw [map_one]; rfl
      map_add' := fun g h => by
        change Multiplicative.toAdd (φ (g.toMul * h.toMul)) = _
        rw [map_mul]
        rfl }
  refine ⟨χ, ?_, fun g => congrArg Multiplicative.toAdd (hφ g)⟩
  intro a
  obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd a)
  exact ⟨Additive.ofMul (π g), congrArg Multiplicative.toAdd ((hφ g).trans hg)⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_unramifiedLevel_character
