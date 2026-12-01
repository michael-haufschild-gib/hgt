import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneClasses
import Mathlib.Algebra.Module.Submodule.Equiv

/-! The intersection of the monodromy kernel with the image
of a power of monodromy is preserved by the Weil action and
by isomorphisms of Weil–Deligne representations. -/

noncomputable section

open NumberField IsDedekindDomain Module Representation
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.WeilDeligne.WDRep

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem comm_pow_apply (a : WDRep h V) (σ : Weil h) (k : ℕ) (v : V) :
    a.ρ σ ((a.N ^ k) v) = ((((normV w : ℕ) : ℂ) ^ deg σ) ^ k) • (a.N ^ k) (a.ρ σ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', End.mul_apply]
    rw [a.comm_apply, ih, map_smul, smul_smul]

/-- Endpoints of monodromy strings of length greater than `k`. -/
def monodromyLayer (a : WDRep h V) (k : ℕ) : Subrepresentation a.ρ where
  toSubmodule := LinearMap.ker a.N ⊓ LinearMap.range (a.N ^ k)
  apply_mem_toSubmodule := fun σ {x} hx => by
    obtain ⟨hx₀, ⟨u, hu⟩⟩ := hx
    have hq : ((normV w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot
    have hz := a.comm_apply σ x
    rw [LinearMap.mem_ker.mp hx₀, map_zero] at hz
    refine ⟨LinearMap.mem_ker.mpr ((smul_eq_zero.mp hz.symm).resolve_left (zpow_ne_zero _ hq)), ?_⟩
    refine ⟨((((normV w : ℕ) : ℂ) ^ deg σ) ^ k) • a.ρ σ u, ?_⟩
    rw [map_smul, ← a.comm_pow_apply σ k u, hu]

theorem Iso.monodromyLayer_equiv {a : WDRep h V} {b : WDRep h W} (hab : a.Iso b) (k : ℕ) :
    Nonempty ((a.monodromyLayer k).toRepresentation.Equiv (b.monodromyLayer k).toRepresentation) := by
  obtain ⟨e, hρ, hN⟩ := hab
  have hpow (k : ℕ) (x : V) : e ((a.N ^ k) x) = (b.N ^ k) (e x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', End.mul_apply]
      rw [hN, ih]
  have hmem (x : V) : e x ∈ (b.monodromyLayer k).toSubmodule ↔ x ∈ (a.monodromyLayer k).toSubmodule := by
    change (b.N (e x) = 0 ∧ ∃ z, (b.N ^ k) z = e x) ↔
      (a.N x = 0 ∧ ∃ z, (a.N ^ k) z = x)
    rw [← hN, e.map_eq_zero_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨u, rfl⟩ := e.surjective z
      exact ⟨u, e.injective ((hpow k u).trans hz)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e u, (hpow k u).symm⟩
  have hmap : (a.monodromyLayer k).toSubmodule.map e.toLinearMap = (b.monodromyLayer k).toSubmodule := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Submodule.mem_map, hmem]
    exact ⟨fun ⟨z, hz, hzx⟩ => (e.injective hzx) ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨Representation.Equiv.mk (e.ofSubmodules _ _ hmap) fun σ => LinearMap.ext fun x => ?_⟩
  exact Subtype.ext (hρ σ x.val)

end GlobalTheory.WeilDeligne.WDRep

#print axioms GlobalTheory.WeilDeligne.WDRep.Iso.monodromyLayer_equiv
