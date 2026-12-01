import Mathlib.GroupTheory.IndexNormal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CongruenceInertiaCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CompactInvariantCharacterRank
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.SquareZeroEndomorphismCardinality
import Mathlib.Tactic.Group

/-! An index-two extension acts on the subgroup's binary character
module by an involution. Its difference from the identity has square
zero, so the invariant character bound controls all characters. -/

noncomputable section

namespace UpperTheory.V.FW

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

private theorem CharOff.innerConjugation {U : Subgroup G} {S : Set G}
    (φ : CharOff U S 2) (g u : U) : φ.val (g * u * g⁻¹) = φ.val u := by
  have h1 := φ.2.2.1 (1 : U) 1
  rw [mul_one] at h1
  have h0 : φ.val 1 = 0 := add_left_cancel (h1.symm.trans (add_zero _).symm)
  have h := φ.2.2.1 g g⁻¹
  rw [mul_inv_cancel, h0] at h
  rw [φ.2.2.1, φ.2.2.1, add_right_comm, ← h, zero_add]

theorem card_binary_characters_of_index_two [CompactSpace G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (h₂ : U.index = 2)
    (S : Set G) (hSU : S ⊆ U) (hS : ∀ (g s : G), s ∈ S → g * s * g⁻¹ ∈ S)
    (hfin : {φ : G → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ g ∈ S, φ g = 0}.Finite) :
    Finite (CharOff U S 2) ∧ Nat.card (CharOff U S 2) ≤
      {φ : G → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
        ∀ g ∈ S, φ g = 0}.ncard ^ 2 := by
  classical
  letI := Subgroup.normal_of_index_eq_two h₂
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (G ⧸ U) := isCyclic_of_prime_card h₂
  have hU' : U ≠ ⊤ := by intro h; rw [h, Subgroup.index_top] at h₂; omega
  obtain ⟨σ, _, hσ⟩ := SetLike.not_le_iff_exists.mp (fun h : ⊤ ≤ U => hU' (eq_top_iff.mpr h))
  let c : U →* U := ((MulAut.conj σ).toMonoidHom.comp U.subtype).codRestrict U
    (fun u => Subgroup.Normal.conj_mem inferInstance _ u.2 σ)
  have hc : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let M := CharOff U S 2
  have hmem (φ : M) : (fun u => φ.val u + φ.val (c u)) ∈ M := by
    refine ⟨φ.2.1.add (φ.2.1.comp_continuous hc), ?_, ?_⟩
    · intro x y
      simp only [map_mul, φ.2.2.1]
      ac_rfl
    · intro u hu
      have hs : (c u).val ∈ S := hS σ u.val hu
      change φ.val u + φ.val (c u) = 0
      rw [φ.2.2.2 _ hu, φ.2.2.2 _ hs, add_zero]
  let δ : M →+ M := AddMonoidHom.mk' (fun φ => ⟨_, hmem φ⟩) (fun x y => by
    apply Subtype.ext
    funext u
    change (x.val u + y.val u) + (x.val (c u) + y.val (c u)) =
      (x.val u + x.val (c u)) + (y.val u + y.val (c u))
    ac_rfl)
  have hδ₂ (φ : M) : δ (δ φ) = 0 := by
    let τ : U := ⟨σ * σ, Subgroup.mul_self_mem_of_index_two h₂ σ⟩
    apply Subtype.ext
    funext u
    have hcc : c (c u) = τ * u * τ⁻¹ := Subtype.ext (by
      change σ * (σ * u.val * σ⁻¹) * σ⁻¹ = (σ * σ) * u.val * (σ * σ)⁻¹
      group)
    change (φ.val u + φ.val (c u)) + (φ.val (c u) + φ.val (c (c u))) = 0
    rw [hcc, CharOff.innerConjugation φ]
    calc
      _ = (φ.val u + φ.val (c u)) + (φ.val u + φ.val (c u)) :=
        congrArg ((φ.val u + φ.val (c u)) + ·) (add_comm _ _)
      _ = (φ.val u + φ.val u) + (φ.val (c u) + φ.val (c u)) :=
        add_add_add_comm _ _ _ _
      _ = 0 := by rw [zmod_two_add_self, zmod_two_add_self, add_zero]
  have hfix (φ : δ.ker) (u : U) : φ.val.val (c u) = φ.val.val u := by
    have h : φ.val.val u + φ.val.val (c u) = 0 :=
      congrArg (fun ψ : M => ψ.val u) (show δ φ.val = 0 from φ.2)
    exact add_left_cancel (h.trans (zmod_two_add_self _).symm)
  have hinv (φ : δ.ker) (g : G) (u : U) :
      φ.val.val ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = φ.val.val u := by
    by_cases hg : g ∈ U
    · exact CharOff.innerConjugation φ.val ⟨g, hg⟩ u
    · have hn : σ⁻¹ ∉ U := fun h => hσ (inv_inv σ ▸ U.inv_mem h)
      let t : U := ⟨σ⁻¹ * g, (Subgroup.mul_mem_iff_of_index_two h₂).mpr
        ⟨fun h => (hn h).elim, fun h => (hg h).elim⟩⟩
      have he : (⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ : U) =
          c (t * u * t⁻¹) := by
        apply Subtype.ext
        change g * u.val * g⁻¹ = σ * ((σ⁻¹ * g) * u.val * (σ⁻¹ * g)⁻¹) * σ⁻¹
        group
      rw [he, hfix φ, CharOff.innerConjugation φ.val]
  let X := {φ : U → ZMod 2 // IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    (∀ u : U, u.val ∈ S → φ u = 0) ∧
    ∀ (g : G) (u : U), φ ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = φ u}
  obtain ⟨hX, hcard⟩ := finite_card_invariant_characters_of_open_cyclic_quotient 2 U hU hcyc S hSU hfin
  letI : Finite X := hX
  let i (φ : δ.ker) : X := ⟨φ.val.val, φ.val.2.1, φ.val.2.2.1, φ.val.2.2.2, hinv φ⟩
  have hi : Function.Injective i := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : X => z.val) e
  exact finite_card_of_squareZero_additiveEnd δ hδ₂ _
    ⟨Finite.of_injective i hi, (Nat.card_le_card_of_injective i hi).trans hcard⟩

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.card_binary_characters_of_index_two
