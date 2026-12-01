import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.WildResidualUnipotence
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.WildInertiaSubgroup
import GaloisForLFunctions.WindowedLandauTheory.SharpRestriction.LevelLetterCocycles.DataN
import Mathlib.Data.Nat.Factorization.Basic

/-! An inertia character of prime exponent different from the residue
characteristic is determined by its value on a tame generator. -/

noncomputable section

open NumberField
open WindowedLandauTheory.BasicNotions WindowedLandauTheory.ConjugateSelfDual
open ReciprocityTheory.Gal

namespace GlobalTheory.TameKummer

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω)
    (l : ℕ) [Fact l.Prime]

theorem additiveCharacter_eq_zero_of_tameGen
    (hl : ¬ A.valuation (l : Ω) < 1)
    (γ : Ine (F := F) A) (hγ : TameGenAt A γ.val)
    (φ : Ine (F := F) A → ZMod l) (hφ : IsLocallyConstant φ)
    (hm : ∀ a b, φ (a * b) = φ a + φ b) (h0 : φ γ = 0) :
    ∀ σ, φ σ = 0 := by
  let I := Ine (F := F) A
  have h1 : φ 1 = 0 := by
    have e := hm 1 1
    rw [mul_one] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hinv (a : I) : φ a⁻¹ = -φ a := by
    have e := hm a⁻¹ a
    rw [inv_mul_cancel, h1] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have hpow (a : I) (n : ℕ) : φ (a ^ n) = n • φ a := by
    induction n with
    | zero => simp only [pow_zero, h1, zero_nsmul]
    | succ n ih => rw [pow_succ, hm, ih, succ_nsmul]
  let T : Subgroup I := {
    carrier := φ ⁻¹' {0}
    one_mem' := h1
    mul_mem' := fun {a b} ha hb => by
      change φ (a * b) = 0
      rw [hm, show φ a = 0 from ha, show φ b = 0 from hb, add_zero]
    inv_mem' := fun {a} ha => by
      change φ a⁻¹ = 0
      rw [hinv, show φ a = 0 from ha, neg_zero] }
  have hT : IsOpen (T : Set I) := hφ {0}
  obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.mp hT
  have hO1 : (1 : G F Ω) ∈ O := by
    have hm1 : (1 : I) ∈ (T : Set I) := one_mem T
    rw [← hOT] at hm1
    exact hm1
  obtain ⟨L, hL, hOL⟩ := (krullTopology_mem_nhds_one_iff F Ω _).mp (hO.mem_nhds hO1)
  have hindex : L.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have hval : A.valuation (l : Ω) = 1 :=
    le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A l)) (not_lt.mp hl)
  have hW (σ : G F Ω) (hσ : σ ∈ wildInertia A) :
      φ ⟨σ, wildInertia_le_inertia A hσ⟩ = 0 := by
    let s : I := ⟨σ, wildInertia_le_inertia A hσ⟩
    obtain ⟨N, hN, -, hσN⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hindex σ
    have hlp : l.Prime := Fact.out
    obtain ⟨a, m, hm₀, hN'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l hlp.ne_one
    have hsm : σ ^ m ∈ L.fixingSubgroup := by
      refine mem_of_wild_pow_mem A L.fixingSubgroup
        (L.fixingSubgroup_isOpen) _
        (pow_mem hσ m) (n := l ^ a) ?_ ?_
      · rw [Nat.cast_pow, map_pow, hval, one_pow]
        exact lt_irrefl _
      · rwa [← pow_mul, mul_comm m, ← hN']
    have hsT : s ^ m ∈ (T : Set I) := by
      rw [← hOT]
      exact hOL hsm
    have hzero : φ (s ^ m) = 0 := hsT
    rw [hpow, nsmul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (fun hz => hm₀ ((ZMod.natCast_eq_zero_iff m l).mp hz))
  let S := T.map I.subtype
  have hS : IsClosed (S : Set (G F Ω)) :=
    (isClosed_Ine A).isClosedMap_subtype_val _ (T.isClosed_of_isOpen hT)
  have hgen : Subgroup.closure
      (insert γ.val {σ : G F Ω | ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1}) ≤ S := by
    apply (Subgroup.closure_le S).mpr
    intro σ hσ
    rcases Set.mem_insert_iff.mp hσ with rfl | hσ
    · exact ⟨γ, h0, rfl⟩
    · exact ⟨⟨σ, wildInertia_le_inertia A hσ⟩, hW σ hσ, rfl⟩
  intro σ
  obtain ⟨τ, ht, he⟩ := closure_minimal hgen hS (hγ.2 σ.2)
  exact (Subtype.ext he : τ = σ) ▸ ht

end GlobalTheory.TameKummer

#print axioms GlobalTheory.TameKummer.additiveCharacter_eq_zero_of_tameGen
