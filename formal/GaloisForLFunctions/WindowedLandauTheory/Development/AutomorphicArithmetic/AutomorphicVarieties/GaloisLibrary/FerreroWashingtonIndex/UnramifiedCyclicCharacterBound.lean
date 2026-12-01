import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclicQuotientCharacterBound
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic

/-! Characters on a finite conjugation-invariant quotient of an open
normal subgroup with cyclic quotient are bounded by the ambient
characters that annihilate the prescribed inertia elements. -/

noncomputable section

namespace UpperTheory.V.FW

theorem card_characters_of_open_cyclic_quotient (l : ℕ) [Fact l.Prime]
    {G C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group C] [Finite C] (U : Subgroup G) [U.Normal]
    (hU : IsOpen (U : Set G)) (hcyc : IsCyclic (G ⧸ U))
    (f : U →* C) (hf : Function.Surjective f) (hker : IsOpen (f.ker : Set U))
    (hconj : ∀ (g : G) (u : U), f ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = f u)
    (I : Set G)
    (hI : ∀ g ∈ I, ∃ u : U, u.val = g ∧ f u = 1)
    (hfin : {φ : G → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ g ∈ I, φ g = 0}.Finite) :
    Nat.card (C →* Multiplicative (ZMod l)) ≤
      {φ : G → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
        ∀ g ∈ I, φ g = 0}.ncard := by
  let N := f.ker.map U.subtype
  have hmem (u : U) : u.val ∈ N ↔ f u = 1 := by
    constructor
    · rintro ⟨w, hw, he⟩
      have e : w = u := Subtype.ext he
      exact e ▸ hw
    · intro h
      exact ⟨u, h, rfl⟩
  haveI : N.Normal := ⟨fun g hg k => by
    obtain ⟨u, hu, rfl⟩ := hg
    exact (hmem ⟨k * u.val * k⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 k⟩).mpr
      ((hconj k u).trans hu)⟩
  have hN : IsOpen (N : Set G) := hU.isOpenMap_subtype_val _ hker
  letI : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  have hcomm (g u : G) (hu : u ∈ U) : g * u * g⁻¹ * u⁻¹ ∈ N := by
    let u' : U := ⟨u, hu⟩
    let v : U := ⟨g * u * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ hu g⟩
    apply (hmem (v * u'⁻¹)).mpr
    rw [map_mul, map_inv, show f v = f u' from hconj g u', mul_inv_cancel]
  have hbound := card_characters_of_cyclic_quotient l U N hcyc hcomm
  let e₀ := f.liftOfRightInverse (Function.surjInv hf)
    (Function.rightInverse_surjInv hf) (G₃ := Multiplicative (ZMod l))
  have hsub : N.subgroupOf U = f.ker := Subgroup.ext hmem
  let e :
      {χ : U →* Multiplicative (ZMod l) // N.subgroupOf U ≤ χ.ker} ≃ (C →* Multiplicative (ZMod l)) :=
    (Equiv.subtypeEquivRight fun χ => by rw [hsub]).trans e₀
  let X := {φ : G → ZMod l // IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ g ∈ I, φ g = 0}
  haveI : Finite X := hfin.to_subtype
  let d (χ : {χ : G →* Multiplicative (ZMod l) // N ≤ χ.ker}) : X :=
    ⟨fun g => Multiplicative.toAdd (χ.val g), by
      refine ⟨?_, fun a b => by
        change Multiplicative.toAdd (χ.val (a * b)) = _
        rw [map_mul, toAdd_mul], ?_⟩
      · rw [IsLocallyConstant.iff_eventually_eq]
        intro g
        have hn : IsOpen ((fun y => g⁻¹ * y) ⁻¹' (N : Set G)) := hN.preimage (continuous_const.mul continuous_id)
        filter_upwards [hn.mem_nhds (by change g⁻¹ * g ∈ N; rw [inv_mul_cancel]; exact N.one_mem)] with y hy
        have hh : χ.val (g⁻¹ * y) = 1 := χ.2 hy
        have h := congrArg (χ.val g * ·) hh
        rw [← map_mul, mul_inv_cancel_left, mul_one] at h
        exact congrArg Multiplicative.toAdd h
      · intro g hg
        obtain ⟨u, rfl, hu⟩ := hI g hg
        exact congrArg Multiplicative.toAdd (show χ.val u.val = 1 from χ.2 ((hmem u).mpr hu))⟩
  have hd : Function.Injective d := fun χ χ' h => Subtype.ext (MonoidHom.ext fun g =>
    Multiplicative.toAdd.injective (congrArg (fun y : X => y.val g) h))
  calc
    _ = Nat.card {χ : U →* Multiplicative (ZMod l) // N.subgroupOf U ≤ χ.ker} :=
      Nat.card_congr e.symm
    _ ≤ Nat.card {χ : G →* Multiplicative (ZMod l) // N ≤ χ.ker} := hbound
    _ ≤ Nat.card X := Nat.card_le_card_of_injective d hd
    _ = _ := Nat.card_coe_set_eq _

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.card_characters_of_open_cyclic_quotient
