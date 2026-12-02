import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.FractionalActions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A constant shifted action forces a root of the leading gap coefficient -/

open Polynomial Set Filter Topology MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section

/-- A varying real energy gap with finite fibers takes infinitely many values
on every field neighborhood. A locally constant action therefore supplies
infinitely many common roots to the field-variable resultant. -/
theorem pole_of_constant_action (G Q : ℂ[X][X]) (hQ : Q.Monic) (a u : ℝ→ℝ)
    (ha : ∀ v : ℝ, {z | a z=v}.Finite) (hu : ∀ v : ℝ, {z | u z=v}.Finite)
    (hG : ∀ z : ℝ, G.eval₂ (evalRingHom (a z:ℂ)) (z:ℂ)=0)
    (hU : ∀ z : ℝ, Q.eval₂ (evalRingHom (z:ℂ)) (u z:ℂ)=0)
    {κ d y c : ℝ} (hκ : κ≠0) (hd : d≠0) (hc : ∀ᶠ z in 𝓝 y, (κ/a z-d)*u z=c) :
    G.leadingCoeff.eval ((κ/d:ℝ):ℂ)=0 := by
  obtain ⟨O,hO,ho,hyo⟩ := mem_nhds_iff.mp hc
  have hInf : O.Infinite := fun hf => (ho.measure_pos volume ⟨y,hyo⟩).ne' (hf.measure_zero volume)
  let T := O \ {z | a z=0}
  have hT : T.Infinite := hInf.sdiff (ha 0)
  have hmul (z : ℝ) (hz : z∈T) : c*a z=(κ-d*a z)*u z := by
    calc
      _ = ((κ/a z-d)*a z)*u z := by rw [←hO hz.1]; ring
      _ = _ := by rw [sub_mul,div_mul_cancel₀ _ hz.2]
  have hcn : c≠0 := by
    intro he
    apply hT (((ha (κ/d)).union (hu 0)).subset ?_)
    intro z hz
    have h := hmul z hz
    rw [he,zero_mul] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact Or.inl ((eq_div_iff hd).mpr ((mul_comm ..).trans (sub_eq_zero.mp h).symm))
    · exact Or.inr h
  have him : (a '' T).Infinite := by
    intro hf
    apply hT ((hf.biUnion (fun v _ => ha v)).subset ?_)
    intro z hz
    exact mem_iUnion.mpr ⟨a z,mem_iUnion.mpr ⟨mem_image_of_mem a hz,rfl⟩⟩
  have hden : κ-d*(κ/d)=0 := by rw [mul_comm d,div_mul_cancel₀ _ hd,sub_self]
  apply exceptional_pole G Q hQ (b:=(c:ℂ)) (κ:=(κ:ℂ)) (d:=(d:ℂ))
    (by exact_mod_cast mul_ne_zero hcn (div_ne_zero hκ hd)) (by exact_mod_cast hden)
  apply (him.image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨(z:ℂ),(u z:ℂ),hG z,hU z,by exact_mod_cast hmul z hz⟩

#print axioms pole_of_constant_action
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
