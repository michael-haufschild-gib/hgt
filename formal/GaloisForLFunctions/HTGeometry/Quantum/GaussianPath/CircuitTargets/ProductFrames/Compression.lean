import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Thinning
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.PhaseCircuit

/-! # Compression at one linear measurement

Each retained gate pays the same penalty. The choice of the next
power sees the modified prefix and the exact suffix, so the errors
and the gate penalties add across arbitrary products. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open DiagonalSynthesis
variable {K : ℕ} {α a b : ℝ} {X Y : Register K}
local instance : CStarAlgebra (Register K) where

/-- A score may be chosen after seeing the target. The approximant
is allowed to depend on this measurement. -/
def Compresses (α : ℝ) (X : Register K) (a : ℝ) : Prop :=
  X ∈ unitary (Register K) ∧
  ∀ L : Register K →ₗ[ℝ] ℝ, (∀ Z, L Z ≤ ‖Z‖) →
    ∃ (s : ℕ) (W : Register K), W ∈ unitary (Register K) ∧ Realizes s W ∧
      L X + α^2*s ≤ L W + 2*α^2*a

theorem Compresses.one (K : ℕ) (α : ℝ) : Compresses α (1 : Register K) 0 := by
  refine ⟨one_mem _,fun L _ => ⟨0,1,one_mem _,Realizes.one K,?_⟩⟩
  simp

theorem Compresses.mono (h : Compresses α X a) (h' : a ≤ b) : Compresses α X b := by
  refine ⟨h.1,?_⟩
  intro L hL
  obtain ⟨s,W,hW,hc,hs⟩ := h.2 L hL
  exact ⟨s,W,hW,hc,hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (by positivity)))⟩

theorem Compresses.mul (hx : Compresses α X a) (hy : Compresses α Y b) :
    Compresses α (X*Y) (a+b) := by
  refine ⟨mul_mem hx.1 hy.1,?_⟩
  intro L hL
  obtain ⟨p,U,hU,hp,h₁⟩ := hx.2 (L.comp (LinearMap.mulRight ℝ Y)) fun Z =>
    (hL (Z*Y)).trans_eq (CStarRing.norm_mul_mem_unitary Z hy.1)
  obtain ⟨q,V,hV,hq,h₂⟩ := hy.2 (L.comp (LinearMap.mulLeft ℝ U)) fun Z =>
    (hL (U*Z)).trans_eq (CStarRing.norm_mem_unitary_mul Z hU)
  refine ⟨p+q,U*V,mul_mem hU hV,hp.mul hq,?_⟩
  change L (X*Y) + α^2*p ≤ L (U*Y) + 2*α^2*a at h₁
  change L (U*Y) + α^2*q ≤ L (U*V) + 2*α^2*b at h₂
  rw [Nat.cast_add]
  linarith only [h₁,h₂]

theorem Compresses.power (hα : 0 < α) (hX : X ∈ unitary (Register K))
    (h : ∀ m : ℕ, Realizes 1 (X^m)) : Compresses α X (weight α ‖X-1‖) := by
  refine ⟨hX,?_⟩
  intro L hL
  rcases choose_power hX L hL hα with hh|⟨m,hm⟩
  · exact ⟨0,1,one_mem _,Realizes.one K,by simpa using hh⟩
  · exact ⟨1,X^m,pow_mem hX m,h m,by simpa using hm⟩

/-- When the target saturates the measurement bound, at most twice
the charged mass of gates survives. -/
theorem Compresses.read (hx : Compresses α X a) (hα : 0 < α) (L : Register K →ₗ[ℝ] ℝ)
    (hL : ∀ Z, L Z ≤ ‖Z‖) (h : L X=1) :
    ∃ (s : ℕ) (W : Register K), W ∈ unitary (Register K) ∧ Realizes s W ∧
      (s:ℝ) ≤ 2*a ∧ 1-L W ≤ 2*α^2*a := by
  obtain ⟨s,W,hW,hc,hs⟩ := hx.2 L hL
  have hu : L W ≤ 1 := (hL W).trans_eq (CStarRing.norm_of_mem_unitary hW)
  rw [h] at hs
  refine ⟨s,W,hW,hc,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos hα 2)
    linarith only [hu,hs]
  · linarith only [hs,mul_nonneg (sq_nonneg α) (Nat.cast_nonneg (α:=ℝ) s)]

#print axioms Compresses.mul
#print axioms Compresses.power
#print axioms Compresses.read

end
end GaloisForLFunctions.HTGeometry.ProductFrames
