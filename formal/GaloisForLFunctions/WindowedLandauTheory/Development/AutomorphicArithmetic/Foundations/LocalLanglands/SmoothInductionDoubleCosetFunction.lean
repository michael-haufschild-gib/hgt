import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction
import Mathlib.Tactic.Group

/-! A vector fixed by the conjugated intersection with an open subgroup
defines an induced function supported on the corresponding double coset. -/

noncomputable section

namespace Representation

variable {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] {P : Subgroup G} (ρ : Representation ℂ P W)
    (x : G) (K : Subgroup G) (v : W)

open Classical in
def doubleCosetFunction (g : G) : W :=
  if h : ∃ p : P, ∃ k ∈ K, g = (p : G) * x * k then ρ h.choose v else 0

variable {ρ x K v}

theorem doubleCosetFunction_eq_zero {g : G}
    (hg : ¬ ∃ p : P, ∃ k ∈ K, g = (p : G) * x * k) :
    doubleCosetFunction ρ x K v g = 0 := by
  unfold doubleCosetFunction
  rw [dif_neg hg]

theorem doubleCosetFunction_apply
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v)
    (p : P) {k : G} (hk : k ∈ K) :
    doubleCosetFunction ρ x K v ((p : G) * x * k) = ρ p v := by
  unfold doubleCosetFunction
  have h : ∃ p' : P, ∃ k' ∈ K, (p : G) * x * k = (p' : G) * x * k' :=
    ⟨p, k, hk, rfl⟩
  rw [dif_pos h]
  obtain ⟨k', hk', he⟩ := h.choose_spec
  let p' := h.choose
  have hmem : ((p'⁻¹ * p : P) : G) ∈ K.map (MulAut.conj x).toMonoidHom := by
    refine ⟨k' * k⁻¹, K.mul_mem hk' (K.inv_mem hk), ?_⟩
    change x * (k' * k⁻¹) * x⁻¹ = (p' : G)⁻¹ * p
    have hp : (p : G) = p' * x * k' * k⁻¹ * x⁻¹ := by
      rw [← he]
      group
    conv_rhs => rw [hp]
    group
  calc
    ρ p' v = ρ p' (ρ (p'⁻¹ * p) v) := by rw [hv _ hmem]
    _ = ρ p v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

private theorem doubleCosetFunction_equivariant
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v)
    (p₀ : P) (g : G) :
    doubleCosetFunction ρ x K v (p₀.val * g) = ρ p₀ (doubleCosetFunction ρ x K v g) := by
  by_cases h : ∃ p : P, ∃ k ∈ K, g = (p : G) * x * k
  · obtain ⟨p, k, hk, rfl⟩ := h
    rw [show p₀.val * (p.val * x * k) = (p₀ * p).val * x * k by
      simp only [Subgroup.coe_mul]; group]
    rw [doubleCosetFunction_apply hv _ hk, doubleCosetFunction_apply hv _ hk,
      map_mul, Module.End.mul_apply]
  · have h' : ¬ ∃ p : P, ∃ k ∈ K, p₀.val * g = (p : G) * x * k := by
      rintro ⟨p, k, hk, he⟩
      refine h ⟨p₀⁻¹ * p, k, hk, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        g = p₀.val⁻¹ * (p₀.val * g) := by group
        _ = _ := by rw [he]; group
    rw [doubleCosetFunction_eq_zero h', doubleCosetFunction_eq_zero h, map_zero]

private theorem doubleCosetFunction_right_mul
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v)
    (g : G) {k₀ : G} (hk₀ : k₀ ∈ K) :
    doubleCosetFunction ρ x K v (g * k₀) = doubleCosetFunction ρ x K v g := by
  by_cases h : ∃ p : P, ∃ k ∈ K, g = (p : G) * x * k
  · obtain ⟨p, k, hk, rfl⟩ := h
    rw [mul_assoc ((p : G) * x) k k₀, doubleCosetFunction_apply hv _ (K.mul_mem hk hk₀),
      doubleCosetFunction_apply hv _ hk]
  · have h' : ¬ ∃ p : P, ∃ k ∈ K, g * k₀ = (p : G) * x * k := by
      rintro ⟨p, k, hk, he⟩
      refine h ⟨p, k * k₀⁻¹, K.mul_mem hk (K.inv_mem hk₀), ?_⟩
      rw [← mul_assoc, ← he, mul_inv_cancel_right]
    rw [doubleCosetFunction_eq_zero h', doubleCosetFunction_eq_zero h]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced function associated to a vector fixed on the stabilizer of the double coset. -/
def smoothInductionDoubleCosetFunction (hK : IsOpen (K : Set G))
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v) :
    (coind P.subtype ρ).smoothVectors := by
  let u : coindV P.subtype ρ :=
    ⟨doubleCosetFunction ρ x K v, doubleCosetFunction_equivariant hv⟩
  refine ⟨u, ((coind P.subtype ρ).mem_smoothVectors u).2
    ((coind P.subtype ρ).isOpen_vectorStabilizer_of_open_subgroup hK ?_)⟩
  intro k hk
  apply Subtype.ext
  funext g
  exact doubleCosetFunction_right_mul hv g hk

theorem smoothInductionDoubleCosetFunction_val (hK : IsOpen (K : Set G))
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v) (g : G) :
    (smoothInductionDoubleCosetFunction hK hv).val.val g = doubleCosetFunction ρ x K v g :=
  rfl

theorem smoothInductionDoubleCosetFunction_act (hK : IsOpen (K : Set G))
    (hv : ∀ p : P, (p : G) ∈ K.map (MulAut.conj x).toMonoidHom → ρ p v = v)
    {k : G} (hk : k ∈ K) :
    smoothInduction P.subtype ρ k (smoothInductionDoubleCosetFunction hK hv) =
      smoothInductionDoubleCosetFunction hK hv := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact doubleCosetFunction_right_mul hv g hk

end Representation

#print axioms Representation.smoothInductionDoubleCosetFunction
