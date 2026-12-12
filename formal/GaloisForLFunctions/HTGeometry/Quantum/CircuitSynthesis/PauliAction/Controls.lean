import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Exponential
import GaloisForLFunctions.HTGeometry.ObserverProfileStability
import GaloisForLFunctions.HTGeometry.ProjectiveContinuousCircuitConeLaw

/-! # Arbitrary spin controls charged by support

Each constant Hamiltonian segment pays its duration times the
weighted Pauli mass. Concatenation imposes no bound on the number
of switches. A segment may be cut at any intermediate action. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
variable {K : ℕ} {r a b : ℝ} {X Y : Reg K}

/-- Exact finite pulse words, including all many-body generators. -/
inductive Drive (r : ℝ) : Reg K → ℝ → Prop where
  | pulse (H : selfAdjoint (Reg K)) (t : ℝ) :
      Drive r (unitaryEvolution H.val t) (|t| * mass r H.val)
  | mul {U V : Reg K} {u v : ℝ} (hU : Drive r U u) (hV : Drive r V v) : Drive r (U*V) (u+v)

theorem Drive.unitary_mem (h : Drive r X a) : X ∈ unitary (Reg K) := by
  induction h with
  | pulse H t => exact unitaryEvolution_mem_unitary H.2 t
  | mul _ _ hx hy => exact mul_mem hx hy

theorem Drive.nonneg (hr : 1 ≤ r) (h : Drive r X a) : 0 ≤ a := by
  induction h with
  | pulse H t => exact mul_nonneg (abs_nonneg _) (mass_nonneg hr _)
  | mul _ _ hx hy => exact add_nonneg hx hy

theorem Drive.one (r : ℝ) (K : ℕ) : Drive r (1 : Reg K) 0 := by
  simpa only [unitaryEvolution,zero_smul,NormedSpace.exp_zero,abs_zero,zero_mul] using
    Drive.pulse (r:=r) (0 : selfAdjoint (Reg K)) 0

theorem Drive.split (h : Drive r X a) {c : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) :
    ∃ U V : Reg K, Drive r U c ∧ Drive r V (a-c) ∧ X=U*V := by
  induction h generalizing c with
  | pulse H t =>
    let u := mass r H.val
    have h₁ : 0 < |t| * u ∨ c=0 := by
      rcases hc.eq_or_lt with h|h
      · exact Or.inr h.symm
      · exact Or.inl (h.trans_le ha)
    rcases h₁ with hp|h₀
    · let f := c/(|t| * u)
      have hf₀ : 0 ≤ f := div_nonneg hc hp.le
      have hf : f ≤ 1 := (div_le_one hp).mpr ha
      have he : |f*t| * u=c := by
        rw [abs_mul,abs_of_nonneg hf₀,mul_assoc]
        exact div_mul_cancel₀ _ hp.ne'
      have hd : |t-f*t| * u=|t| * u-c := by
        rw [←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hf),sub_mul,one_mul,sub_mul]
        rw [abs_mul,abs_of_nonneg hf₀] at he
        rw [he]
      refine ⟨unitaryEvolution H.val (f*t),unitaryEvolution H.val (t-f*t),?_,?_,?_⟩
      · rw [←he]
        exact Drive.pulse H _
      · change Drive r _ (|t| * u-c)
        rw [←hd]
        exact Drive.pulse H _
      · simpa only [sub_sub_cancel] using (unitaryEvolution_sub_mul H t (t-f*t)).symm
    · rw [h₀,sub_zero]
      exact ⟨1,_,Drive.one r K,Drive.pulse H t,(Matrix.one_mul _).symm⟩
  | @mul U V u v hU hV iu iv =>
    by_cases h : c ≤ u
    · obtain ⟨W,Z,hW,hZ,he⟩ := iu hc h
      refine ⟨W,Z*V,hW,?_,by rw [he,Matrix.mul_assoc]⟩
      rw [show u+v-c = u-c+v by ring]
      exact hZ.mul hV
    · obtain ⟨W,Z,hW,hZ,he⟩ := iv (c:=c-u) (by linarith only [h]) (by linarith only [ha])
      refine ⟨U*W,Z,?_,?_,by rw [he,Matrix.mul_assoc]⟩
      · exact (show u+(c-u)=c by ring) ▸ hU.mul hW
      · rw [show u+v-c = v-(c-u) by ring]
        exact hZ

theorem generator_mass (r : ℝ) (H : Reg K) (t : ℝ) :
    mass r (t • ((-Complex.I) • H)) = |t| * mass r H := by
  rw [←smul_assoc,Complex.real_smul,mass_smul,norm_mul,norm_neg,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem Drive.short_aux (hr : 1 ≤ r) (h : Drive r X a) (ha : a ≤ 1/4) :
    mass r (X-1) ≤ 2*a+8*a^2 := by
  induction h with
  | pulse H t =>
    rw [unitaryEvolution,←generator_mass]
    exact (exp_step hr _ ((generator_mass ..).le.trans (ha.trans (by norm_num)))).trans
      (le_add_of_nonneg_right (by positivity))
  | @mul U V u v hU hV iu iv =>
    have hu := hU.nonneg hr
    have hv := hV.nonneg hr
    have h₁ : u ≤ 1/4 := by linarith only [ha,hv]
    have h₂ : v ≤ 1/4 := by linarith only [ha,hu]
    have h₃ : mass r (U-1) ≤ 4*u := by nlinarith only [iu h₁,mul_le_mul_of_nonneg_right h₁ hu]
    have h₄ : mass r (V-1) ≤ 4*v := by nlinarith only [iv h₂,mul_le_mul_of_nonneg_right h₂ hv]
    rw [show U*V-1 = (U-1)+(V-1)+(U-1)*(V-1) by noncomm_ring]
    apply (mass_add hr ..).trans
    apply (add_le_add ((mass_add hr ..).trans (add_le_add (iu h₁) (iv h₂)))
      ((mass_mul hr ..).trans (mul_le_mul h₃ h₄ (mass_nonneg hr _) (by positivity)))).trans_eq
    ring

theorem Drive.short (hr : 1 ≤ r) (h : Drive r X a) (ha : a ≤ 1/4) :
    mass r (X-1) ≤ 4*a := by
  nlinarith only [h.short_aux hr ha,mul_le_mul_of_nonneg_right ha (h.nonneg hr)]

#print axioms Drive.split
#print axioms Drive.short

end
end GaloisForLFunctions.HTGeometry.PauliAction
