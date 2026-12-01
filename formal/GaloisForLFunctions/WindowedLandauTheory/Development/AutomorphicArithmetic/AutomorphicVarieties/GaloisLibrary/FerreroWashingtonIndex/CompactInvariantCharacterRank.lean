import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.UnramifiedCyclicCharacterBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IncreasingUnionCardinality

/-! A finite collection of invariant continuous characters on an
open subgroup factors through a single finite quotient. A cyclic
quotient bound applied there controls the entire character set. -/

noncomputable section

namespace UpperTheory.V.FW

theorem finite_card_invariant_characters_of_open_cyclic_quotient
    (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U : Subgroup G) [U.Normal]
    (hU : IsOpen (U : Set G)) (hcyc : IsCyclic (G ⧸ U))
    (I : Set G) (hIU : I ⊆ U)
    (hfin : {φ : G → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ g ∈ I, φ g = 0}.Finite) :
    let X := {φ : U → ZMod l // IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      (∀ u : U, u.val ∈ I → φ u = 0) ∧
      ∀ (g : G) (u : U), φ ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = φ u}
    Finite X ∧ Nat.card X ≤
      {φ : G → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
        ∀ g ∈ I, φ g = 0}.ncard := by
  classical
  intro X
  apply Kum.finite_card_of_finsets_le
  intro T
  let e (φ : T) : U →* Multiplicative (ZMod l) := {
    toFun u := Multiplicative.ofAdd (φ.val.val u)
    map_one' := by
      have h := φ.val.2.2.1 (1 : U) 1
      rw [mul_one] at h
      have h₀ : φ.val.val 1 = (0 : ZMod l) := add_left_cancel (h.symm.trans (add_zero _).symm)
      exact congrArg (fun t : ZMod l => Multiplicative.ofAdd t) h₀
    map_mul' x y := congrArg (fun t : ZMod l => Multiplicative.ofAdd t) (φ.val.2.2.1 x y) }
  let f : U →* (T → Multiplicative (ZMod l)) := {
    toFun u φ := e φ u
    map_one' := funext fun φ => map_one (e φ)
    map_mul' x y := funext fun φ => map_mul (e φ) x y }
  let C := f.range
  let F : U →* C := f.rangeRestrict
  have hF : Function.Surjective F := f.rangeRestrict_surjective
  have hker : IsOpen (F.ker : Set U) := by
    have he : (F.ker : Set U) = ⋂ φ : T, {u : U | φ.val.val u = 0} := by
      ext u
      rw [Set.mem_iInter]
      change F u = 1 ↔ _
      constructor
      · intro h φ
        exact congrFun (congrArg Subtype.val h) φ
      · intro h
        exact Subtype.ext (funext h)
    rw [he]
    exact isOpen_iInter_of_finite fun φ => φ.val.2.1.isOpen_fiber 0
  have hγ (g : G) (u : U) :
      F ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = F u :=
    Subtype.ext (funext fun φ => φ.val.2.2.2.2 g u)
  have hI (g : G) (hg : g ∈ I) : ∃ u : U, u.val = g ∧ F u = 1 :=
    ⟨⟨g, hIU hg⟩, rfl, Subtype.ext (funext fun φ => φ.val.2.2.2.1 _ hg)⟩
  let d (φ : T) : C →* Multiplicative (ZMod l) := {
    toFun c := c.val φ
    map_one' := rfl
    map_mul' x y := rfl }
  have hd : Function.Injective d := by
    intro φ ψ h
    apply Subtype.ext
    apply Subtype.ext
    funext u
    exact congrArg (fun k : C →* Multiplicative (ZMod l) => k (F u)) h
  letI : Finite (C →* Multiplicative (ZMod l)) :=
    Finite.of_injective (fun h : C →* Multiplicative (ZMod l) => (h : C → Multiplicative (ZMod l)))
      DFunLike.coe_injective
  have h := (Nat.card_le_card_of_injective d hd).trans
    (card_characters_of_open_cyclic_quotient l U hU hcyc F hF hker hγ I hI hfin)
  have hc : Nat.card T = T.card := by simp
  rwa [hc] at h

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.finite_card_invariant_characters_of_open_cyclic_quotient
