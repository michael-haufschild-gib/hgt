import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Selected
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Separation

/-! # Detuning a growing subsection of the original register

Only the retained moments are truncated. The perturbation still uses
every Gaussian coefficient and the exact full-register spectrum. -/

open Matrix Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
open FiniteDates FirstGate.ResponseWeights Dephasing.PairedFields
noncomputable section
variable {n d : ℕ}

private def estimate (h g : Coeff n) (a b : ℝ) (f : Fin d → (Fin (n+2) → Bool)) (i : Fin d) :=
  a*(generator h).2.isHermitian.eigenvalues (f i) +
  b * ∑ l, g l * localMean (WithLp.toLp 2 h) l (f i)

private theorem one_charge {h : Coeff n} {j : Fin d → Fin (n+2)}
    {f : Fin d → (Fin (n+2) → Bool)} {S : Finset (Fin d)} {r : ℝ} (hr : 0 < r)
    (hc : Controls (readings (WithLp.toLp 2 h) j f) S (r^8)) (a : ℝ)
    {m : Fin d → ℤ} (hn : m ≠ 0) (hz : ∀ i ∈ S, m i = 0) :
    (fieldLaw n).real {g | |form (estimate h g a (r^10) f) m| < 2*r^19} ≤ 2*r := by
  let v := fun i => (m i:ℂ)
  let L (l : PathLabel n) := ∑ i, (m i:ℝ) * localMean (WithLp.toLp 2 h) l (f i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hv : 1 ≤ ‖v i‖ := by
    unfold v
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hi
  obtain ⟨u,hu⟩ := hc v (fun i hi => by simp only [v,hz i hi,Int.cast_zero]) i
  let l : PathLabel n := .inl (j u,2)
  have he : (readings (WithLp.toLp 2 h) j f *ᵥ v) u = (L l:ℂ) := by
    simp only [readings,Matrix.mulVec,dotProduct,Matrix.of_apply,L,l,v,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by push_cast; rw [mul_comm]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hu
  have hl : r^8 ≤ |L l| := (le_mul_of_one_le_right (by positivity) hv).trans hu
  have eq (g : Coeff n) : form (estimate h g a (r^10) f) m =
      a*form ((generator h).2.isHermitian.eigenvalues ∘ f) m + ∑ l, g l * (r^10 * L l) := by
    simp only [form,estimate,L,Function.comp_apply,mul_add,sum_add_distrib,mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  apply affine_price _ _ l (by positivity)
  · rw [abs_mul,abs_of_pos (by positivity : 0 < r^10)]
    exact mul_pos (by positivity) ((by positivity : 0 < r^8).trans_le hl)
  · rw [abs_mul,abs_of_pos (by positivity : 0 < r^10)]
    calc
      _ = 2*r*(r^10*r^8) := by ring
      _ ≤ _ := by gcongr

private theorem list_price (hd : 3 ≤ d) (he : d ≤ n+2) {h : Coeff n} {j : Fin d → Fin (n+2)}
    {f : Fin d → (Fin (n+2) → Bool)} {S : Finset (Fin d)}
    (hc : Controls (readings (WithLp.toLp 2 h) j f) S (radius (n+2) d^8)) (a : ℝ) :
    let r := radius (n+2) d
    (fieldLaw n).real {g | ¬spaced S (estimate h g a (r^10) f) (2*r^19)} ≤
      1/((n+2:ℕ):ℝ)^2 := by
  intro r
  have hr : 0 < r := radius_pos (by omega) _
  let B := (band d).filter fun m => m ≠ 0 ∧ ∀ i ∈ S, m i = 0
  let E (m : Fin d → ℤ) := {g : Coeff n | |form (estimate h g a (r^10) f) m| < 2*r^19}
  have hsub : {g | ¬spaced S (estimate h g a (r^10) f) (2*r^19)} ⊆ ⋃ m ∈ B, E m := by
    intro g hg
    change ¬spaced _ _ _ at hg
    unfold spaced at hg
    push Not at hg
    obtain ⟨m,hm,hn,hz,hval⟩ := hg
    exact Set.mem_iUnion₂.mpr ⟨m,mem_filter.mpr ⟨hm,hn,hz⟩,hval⟩
  have hp (m) (hm : m ∈ B) : (fieldLaw n).real (E m) ≤ 2*r :=
    one_charge hr hc a (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le B E).trans _)
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  have hb : B.card ≤ (2*d+1)^d := (card_filter_le ..).trans_eq (band_size _)
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb :
    (B.card:ℝ) ≤ (2*(d:ℝ)+1)^d) (by positivity)) (charge_cost (by omega) (by omega) he)

theorem slice_bound (hd : 3 ≤ d) (he : d ≤ n+2) (hD : 2^(n+2) ≤ (n+2)^d)
    (j : Fin d → Fin (n+2)) {a : ℝ} (ha : 0 ≤ a)
    (h : Coeff n) (hh : regular n h) (hj : largeAt n j (fun i => h (pathCoeffEquiv n i))) :
    let r := radius (n+2) d
    let ε := r^19/((n+2:ℕ):ℝ)^2
    (fieldLaw n).real {g | let x : FieldPair n := fun i => (h i,g i)
      rotated a (r^10) x ∈ rejected n d (r^19) ∧ excess a (r^10) x < ε} ≤
        1/((n+2:ℕ):ℝ)^2 := by
  intro r ε
  obtain ⟨hi,_,hsize⟩ := hh
  obtain ⟨f,S,hS,hc⟩ := selected he hD (WithLp.toLp 2 h) j hi hj hsize
  apply le_trans _ (list_price hd he hc a)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro g ⟨hmiss,hx⟩ hsep
  let x : FieldPair n := fun i => (h i,g i)
  choose k hk using fun i => match_energy ha (r^10) x (f i)
  have hp (i) : |(generator (rotated a (r^10) x)).2.isHermitian.eigenvalues (k i) -
      estimate h g a (r^10) f i| ≤ ε := (hk i).trans hx.le
  have hε : (d:ℝ)^2 * ε ≤ r^19 := by
    have hv : 0 ≤ ε := by unfold ε r radius; positivity
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) d)
      (Nat.cast_le.mpr he) 2) hv).trans_eq
    exact mul_div_cancel₀ _ (by positivity : ((n+2:ℕ):ℝ)^2 ≠ 0)
  exact hmiss ⟨S,k,hS,spaced_approx hsep hp hε⟩

#print axioms slice_bound
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
