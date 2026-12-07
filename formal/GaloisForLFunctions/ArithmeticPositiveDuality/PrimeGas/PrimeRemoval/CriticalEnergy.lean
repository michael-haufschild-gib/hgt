import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CutoffState

/-! # Hamiltonian energy recovered by removing a factor from the gas -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology

private theorem reading_eventually (s : ℂ) (d : ℕ+) :
    reading s d =ᶠ[atTop] window (-2*s.re) d := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact reading_eq s d hN

/-- Normalizing the squared removal error by the predicted vacuum probability produces
precisely the energy of the removed factor on the critical line. -/
theorem reads_energy {s : ℂ} (hs : s.re = 1/2) (d : ℕ+) :
    Tendsto (reading s d) atTop (𝓝 (energy d)) := by
  have e : -2*s.re = -1 := by rw [hs]; norm_num
  apply (harmonic_window d.pos).congr'
  simpa only [e] using (reading_eventually s d).symm

theorem reads_zero {s : ℂ} (hs : 1/2 < s.re) (d : ℕ+) :
    Tendsto (reading s d) atTop (𝓝 0) :=
  (window_zero (by linarith only [hs] : -2*s.re < -1) d.pos).congr' (reading_eventually s d).symm

theorem reads_infinity {s : ℂ} (hs : s.re < 1/2) {d : ℕ+} (hd : 1 < d) :
    Tendsto (reading s d) atTop atTop :=
  (window_infinite (by linarith only [hs] : -1 < -2*s.re) (show 1 < (d:ℕ) from hd)).congr'
    (reading_eventually s d).symm

/-- For any single nontrivial factor, the finite positive limiting readings are
classified by the real part and by the Hamiltonian, including their numerical value. -/
theorem finite_positive_iff (s : ℂ) {d : ℕ+} (hd : 1 < d) (E : ℝ) :
    (0 < E ∧ Tendsto (reading s d) atTop (𝓝 E)) ↔ s.re=1/2 ∧ E=energy d := by
  constructor
  · rintro ⟨pos,h⟩
    rcases lt_trichotomy s.re (1/2) with left | line | right
    · exact ((not_tendsto_atTop_of_tendsto_nhds h) (reads_infinity left hd)).elim
    · exact ⟨line,tendsto_nhds_unique h (reads_energy line d)⟩
    · exact (pos.ne' (tendsto_nhds_unique h (reads_zero right d))).elim
  · rintro ⟨line,rfl⟩
    exact ⟨Real.log_pos (by exact_mod_cast (show 1 < (d:ℕ) from hd)), reads_energy line d⟩

/-- One prime-removal measurement detects full probability conservation by the
cyclic-order divisor splitter on the entire Hilbert space. -/
theorem positive_reading_iff_isometry (s : ℂ) {d : ℕ+} (hd : 1 < d) :
    (∃ E : ℝ, 0 < E ∧ Tendsto (reading s d) atTop (𝓝 E)) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = split s f x := by
  rw [split_isometric_iff]
  constructor
  · rintro ⟨E,h⟩
    exact ((finite_positive_iff s hd E).mp h).1
  · intro line
    exact ⟨energy d,(finite_positive_iff s hd _).mpr ⟨line,rfl⟩⟩

/-- The finite energy window splits at the intermediate cutoff after removing a. -/
theorem window_product (t : ℝ) (a b N : ℕ) :
    window t (a*b) N = window t a N + window t b (N/a) := by
  simp only [window_eq,Nat.div_div_eq_div_mul]
  ring

/-- Reading a product costs the sum of the energies of its prime occupations. -/
theorem reads_product {s : ℂ} (hs : s.re=1/2) (a b : ℕ+) :
    Tendsto (reading s (a*b)) atTop (𝓝 (energy a + energy b)) := by
  rw [←energy_mul]
  exact reads_energy hs _

#print axioms finite_positive_iff
#print axioms positive_reading_iff_isometry
#print axioms reads_product
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
