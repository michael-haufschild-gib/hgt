import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.IndexTwoCharacterRank
import Mathlib.GroupTheory.IndexNormal

/-! The binary character bound for index two also applies to a
subgroup of a compact subgroup, with index dividing two. -/

noncomputable section

namespace UpperTheory.V.FW

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem card_binary_characters_of_index_dvd_two [CompactSpace G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (h₂ : U.index ∣ 2)
    (S : Set G) (hSU : S ⊆ U) (hS : ∀ (g s : G), s ∈ S → g * s * g⁻¹ ∈ S)
    (hfin : {φ : G → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ g ∈ S, φ g = 0}.Finite) :
    Finite (CharOff U S 2) ∧ Nat.card (CharOff U S 2) ≤
      {φ : G → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
        ∀ g ∈ S, φ g = 0}.ncard ^ 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp h₂ with e | e
  · rw [Subgroup.index_eq_one] at e
    subst U
    let A := {φ : G → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ g ∈ S, φ g = 0}
    let E : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
    have hE : Continuous E := continuous_id.subtype_mk _
    let j (φ : CharOff (⊤ : Subgroup G) S 2) : A :=
      ⟨fun g => φ.val (E g), φ.2.1.comp_continuous hE,
        fun g h => by
          change φ.val (E (g * h)) = φ.val (E g) + φ.val (E h)
          rw [map_mul]
          exact φ.2.2.1 _ _,
        fun g hg => φ.2.2.2 (E g) hg⟩
    have hj : Function.Injective j := by
      intro φ ψ he
      apply Subtype.ext
      funext u
      obtain ⟨g, rfl⟩ := E.surjective u
      exact congrFun (congrArg (fun x : A => x.val) he) g
    letI : Finite A := hfin.to_subtype
    letI : Nonempty A := ⟨⟨0, IsLocallyConstant.const _, by simp, by simp⟩⟩
    have hA : 1 ≤ Nat.card A := Nat.card_pos
    refine ⟨Finite.of_injective j hj, (Nat.card_le_card_of_injective j hj).trans ?_⟩
    change Nat.card A ≤ Nat.card A ^ 2
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_le_mul_left (Nat.card A) hA
  · exact card_binary_characters_of_index_two U hU e S hSU hS hfin

theorem finite_card_binary_characters_of_relIndex_dvd_two
    (V U : Subgroup G) [CompactSpace V] (hUV : U ≤ V)
    (hU : IsOpen (U.subgroupOf V : Set V)) (h₂ : U.relIndex V ∣ 2)
    (S : Set G) (hSU : ∀ g ∈ S, g ∈ V → g ∈ U)
    (hS : ∀ (g s : G), g ∈ V → s ∈ S → g * s * g⁻¹ ∈ S)
    (b : ℕ) (hb : Finite (CharOff V S 2) ∧ Nat.card (CharOff V S 2) ≤ b) :
    Finite (CharOff U S 2) ∧ Nat.card (CharOff U S 2) ≤ b ^ 2 := by
  let H := U.subgroupOf V
  let T := (Subtype.val : V → G) ⁻¹' S
  have hTH : T ⊆ H := fun g hg => hSU g.val hg g.2
  have hconj (g s : V) (hs : s ∈ T) : g * s * g⁻¹ ∈ T := hS g.val s.val g.2 hs
  let A := {φ : V → ZMod 2 | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ g ∈ T, φ g = 0}
  have hA : A.Finite := hb.1
  obtain ⟨hfin, hbound⟩ := card_binary_characters_of_index_dvd_two H hU h₂ T hTH hconj hA
  let e : H ≃* U := Subgroup.subgroupOfEquivOfLe hUV
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let j (φ : CharOff U S 2) : CharOff H T 2 :=
    ⟨fun g => φ.val (e g), φ.2.1.comp_continuous he,
      fun g h => by
          change φ.val (e (g * h)) = φ.val (e g) + φ.val (e h)
          rw [map_mul]
          exact φ.2.2.1 _ _,
      fun g hg => φ.2.2.2 (e g) hg⟩
  have hj : Function.Injective j := by
    intro φ ψ eq
    apply Subtype.ext
    funext u
    obtain ⟨g, rfl⟩ := e.surjective u
    exact congrFun (congrArg (fun x : CharOff H T 2 => x.val) eq) g
  letI := hfin
  refine ⟨Finite.of_injective j hj, (Nat.card_le_card_of_injective j hj).trans (hbound.trans ?_)⟩
  change Nat.card (CharOff V S 2) ^ 2 ≤ b ^ 2
  exact Nat.pow_le_pow_left hb.2 _

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.finite_card_binary_characters_of_relIndex_dvd_two
