import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Scale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Local

/-! # Separating all short charges by one perturbation of the fields -/

open Matrix Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields Dephasing.PairedFields.SpectralEdge
noncomputable section
open FirstGate.ResponseWeights
variable {n : ℕ}

def vector (h : Coeff n) (f : Fin (n+2) → (Fin (n+2) → Bool))
    (m : Fin (n+2) → ℤ) (l : PathLabel n) :=
  ∑ j, (m j:ℝ) * localMean (WithLp.toLp 2 h) l (f j)

/-- At least one longitudinal coefficient is large. The bound is
uniform in the height of the nonzero integer charge. -/
theorem vector_large {h : Coeff n} {f : Fin (n+2) → (Fin (n+2) → Bool)}
    {S : Finset (Fin (n+2))} {c : ℝ} (hc : 0 ≤ c)
    (hctrl : Controls (sites (WithLp.toLp 2 h) f) S c)
    (m : Fin (n+2) → ℤ) (hn : m ≠ 0) (hz : ∀ j ∈ S, m j = 0) :
    ∃ l, c ≤ |vector h f m l| := by
  let v := fun j => (m j : ℂ)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hv : 1 ≤ ‖v j‖ := by
    unfold v
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hj
  obtain ⟨i,hi⟩ := hctrl v (fun a ha => by simp only [v,hz a ha,Int.cast_zero]) j
  refine ⟨.inl (i,2),?_⟩
  have he : (sites (WithLp.toLp 2 h) f *ᵥ v) i = (vector h f m (.inl (i,2)):ℂ) := by
    simp only [sites,Matrix.mulVec,dotProduct,Matrix.of_apply,vector,v,Complex.ofReal_sum]
    exact sum_congr rfl fun a _ => by push_cast; rw [mul_comm]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hi
  exact (le_mul_of_one_le_right hc hv).trans hi

def predicted (h g : Coeff n) (a b : ℝ) (f : Fin (n+2) → (Fin (n+2) → Bool)) (j : Fin (n+2)) :=
  a*(generator h).2.isHermitian.eigenvalues (f j) + b*∑ l, g l *
    localMean (WithLp.toLp 2 h) l (f j)

theorem eval_form (h g : Coeff n) (a b : ℝ) (f : Fin (n+2) → (Fin (n+2) → Bool))
    (m : Fin (n+2) → ℤ) :
    form (predicted h g a b f) m = a * form ((generator h).2.isHermitian.eigenvalues ∘ f) m +
      ∑ l, g l * (b * vector h f m l) := by
  simp only [form,predicted,vector,Function.comp_apply,mul_add,sum_add_distrib,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem prediction_price {h : Coeff n} {f : Fin (n+2) → (Fin (n+2) → Bool)}
    {S : Finset (Fin (n+2))} {r : ℝ} (hr : 0 < r)
    (hctrl : Controls (sites (WithLp.toLp 2 h) f) S (r^8)) (a : ℝ) :
    (fieldLaw n).real {g | ¬spaced S (predicted h g a (r^10) f) (2*r^19)} ≤
      ((2*((n+2:ℕ):ℝ)+1)^(n+2))*(2*r) := by
  let B := (band (n+2)).filter fun m => m ≠ 0 ∧ ∀ j ∈ S, m j = 0
  let E (m : Fin (n+2) → ℤ) :=
    {g : Coeff n | |form (predicted h g a (r^10) f) m| < 2*r^19}
  have hsub : {g | ¬spaced S (predicted h g a (r^10) f) (2*r^19)} ⊆ ⋃ m ∈ B, E m := by
    intro g hg
    change ¬spaced _ _ _ at hg
    unfold spaced at hg
    push Not at hg
    obtain ⟨m,hm,hn,hz,hval⟩ := hg
    exact Set.mem_iUnion₂.mpr ⟨m,mem_filter.mpr ⟨hm,hn,hz⟩,hval⟩
  have hp (m) (hm : m ∈ B) : (fieldLaw n).real (E m) ≤ 2*r := by
    obtain ⟨_,hn,hz⟩ := mem_filter.mp hm
    obtain ⟨l,hl⟩ := vector_large (by positivity) hctrl m hn hz
    dsimp only [E]
    simp_rw [eval_form]
    apply affine_price _ _ l (by positivity)
    · rw [abs_mul,abs_of_pos (by positivity : 0 < r^10)]
      exact mul_pos (by positivity) ((by positivity : 0 < r^8).trans_le hl)
    · rw [abs_mul,abs_of_pos (by positivity : 0 < r^10)]
      calc
        _ = 2*r*(r^10*r^8) := by ring
        _ ≤ _ := by gcongr
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le B E).trans _)
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : B.card ≤ (2*(n+2)+1)^(n+2) := (card_filter_le ..).trans_eq (band_size _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

#print axioms prediction_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
