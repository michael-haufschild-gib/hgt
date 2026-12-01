import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicTorsionFiniteLevels
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicCocycleLifting

/-! The finite twisted duals identify with the prime-power torsion of the opposite p-adic twist. -/

noncomputable section

open ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology

namespace GlobalTheory.TateLimit

variable {l : ℕ} [Fact l.Prime]

def redChar {Γ : Type} [Group Γ] (ψ : Γ →* ℤ_[l]ˣ) (r : ℕ) : Γ →* (ZMod (l ^ r))ˣ :=
  (Units.map (PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r)).toMonoidHom).comp ψ

theorem redChar_coe {Γ : Type} [Group Γ] (ψ : Γ →* ℤ_[l]ˣ) (r : ℕ) (g : Γ) :
    ((redChar ψ r g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) = PadicInt.toZModPow r (ψ g : ℤ_[l]) := rfl

local instance neZero_prime_pow (r : ℕ) : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

local instance finite_tdual (r : ℕ) : Finite (TDual (ZMod (l ^ r)) (ZMod (l ^ r))) := DFunLike.finite _

theorem exists_iota {Γ : Type} [Group Γ] (χ : Γ →* ℤ_[l]ˣ) (e : ℤ) (r : ℕ) :
    ∃ ι : TDual (ZMod (l ^ r)) (ZMod (l ^ r)) →+ QZ l, Function.Injective ι ∧
      (∀ a : QZ l, (l : ℤ_[l]) ^ r • a = 0 ↔ a ∈ Set.range ι) ∧
      ∀ g n, ι (twDual (redChar χ r) (charRep (redChar (χ ^ (e + 1)) r)) g n) =
        scalRep (QZ l) (χ ^ (-e)) g (ι n) := by
  obtain ⟨ι, h1, h2, h3⟩ := (GlobalTheory.qz_torsion_zmod_embedding l).2 r
  let ev : TDual (ZMod (l ^ r)) (ZMod (l ^ r)) →+ ZMod (l ^ r) :=
    { toFun := fun φ => φ 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hlin : ∀ (φ : TDual (ZMod (l ^ r)) (ZMod (l ^ r))) (m : ZMod (l ^ r)), φ m = m * φ 1 :=
    fun φ m => by
      have := LinearMap.map_smul (show ZMod (l ^ r) →ₗ[ZMod (l ^ r)] ZMod (l ^ r) from φ) m 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
  have hev : Function.Bijective ev := by
    refine ⟨fun φ ψ h => TDual.ext fun m => ?_, fun y => ⟨y • TDual.mk LinearMap.id, ?_⟩⟩
    · rw [hlin φ, hlin ψ]; exact congrArg _ h
    · exact mul_one y
  refine ⟨ι.comp ev, h1.comp hev.1, fun a => ?_, fun g n => ?_⟩
  · rw [h2, AddMonoidHom.coe_comp, hev.2.range_comp]
  · change ι (_ * n (_ * 1)) = (((χ ^ (-e)) g : ℤ_[l]ˣ) : ℤ_[l]) • ι (n 1)
    rw [← h3, mul_one, hlin n, ← mul_assoc, redChar_coe, redChar_coe, ← map_mul, ← Units.val_mul]
    congr 4
    simp only [MonoidHom.zpow_apply, map_inv]
    group

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.exists_iota
