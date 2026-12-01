import GaloisForLFunctions.HTGeometry.PhaseGridApproximation

/-! # Independent local eigenphases at two inclusion probabilities -/

namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section

/-- A selected test contributes z⁴, with z a fourth root near one. -/
def phaseReading (p : ℝ) (z : ℂ) := (1-p:ℝ)+(p:ℂ)*z^4

private theorem one_half {z : ℂ} (hz : ‖z‖=1) :
    ‖phaseReading (1/2) z-z^2‖≤2*‖z-1‖^2 := by
  have h : phaseReading (1/2) z-z^2=(1/2:ℂ)*(z-1)^2*(z+1)^2 := by
    simp only [phaseReading,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; ring
  have ha := norm_add_le z 1
  rw [hz,norm_one] at ha
  rw [h,norm_mul,norm_mul,norm_pow,norm_pow]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg ‖z-1‖)
  linarith only [hb]

private theorem one_quarter {z : ℂ} (hz : ‖z‖=1) :
    ‖phaseReading (1/4) z-z‖≤(3/2)*‖z-1‖^2 := by
  have h : phaseReading (1/4) z-z=(1/4:ℂ)*(z-1)^2*(z^2+2*z+3) := by
    simp only [phaseReading,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; ring
  have ha : ‖z^2+2*z+3‖≤6 := by
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_add_le ..) le_rfl).trans
    norm_num [norm_mul,norm_pow,hz]
  rw [h,norm_mul,norm_mul,norm_pow]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg ‖z-1‖)]

private theorem reading_norm {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖=1) :
    ‖phaseReading p z‖≤1 := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hp.2),Real.norm_of_nonneg hp.1]
  linarith

private theorem unit_product (L : List ℂ) (h : ∀ z∈L, ‖z‖=1) : ‖L.prod‖=1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons,norm_mul,h a List.mem_cons_self,one_mul]
    exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

private theorem square_product (L : List ℂ) : (L.map (fun z => z^2)).prod=L.prod^2 := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons,List.prod_cons,List.prod_cons,ih,mul_pow]

private theorem product_error (L : List ℂ) (f g : ℂ → ℂ) (c : ℝ)
    (hf : ∀ z∈L, ‖f z‖≤1) (hg : ∀ z∈L, ‖g z‖=1) (h : ∀ z∈L, ‖f z-g z‖≤c*‖z-1‖^2) :
    ‖(L.map f).prod-(L.map g).prod‖≤c*(L.map (fun z => ‖z-1‖^2)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ht := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
      (fun z hz => hg z (List.mem_cons_of_mem _ hz)) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hh : ‖(L.map g).prod‖=1 := by
      apply unit_product
      intro y hy
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hy
      exact he ▸ hg z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [show f a*(L.map f).prod-g a*(L.map g).prod=
      f a*((L.map f).prod-(L.map g).prod)+(f a-g a)*(L.map g).prod by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,hh,mul_one,mul_add]
    have hb := mul_le_of_le_one_left (norm_nonneg ((L.map f).prod-(L.map g).prod)) (hf a List.mem_cons_self)
    linarith only [hb,ht,h a List.mem_cons_self]

/-- Coherent phase rotation in the joint eigenline survives Bernoulli
sampling with a loss quadratic in the individual fourth-root chords. -/
theorem phase_product_separation (L : List ℂ) (hL : ∀ z∈L, ‖z‖=1) :
    ‖L.prod-1‖≤‖(L.map (phaseReading (1/2))).prod-(L.map (phaseReading (1/4))).prod‖+
      (7/2)*(L.map (fun z => ‖z-1‖^2)).sum := by
  have hh := product_error L _ (fun z => z^2) 2
    (fun z hz => reading_norm (by norm_num : (1/2:ℝ)∈Set.Icc 0 1) (hL z hz))
    (fun z hz => by rw [norm_pow,hL z hz,one_pow]) (fun z hz => one_half (hL z hz))
  have hq := product_error L _ id (3/2)
    (fun z hz => reading_norm (by norm_num : (1/4:ℝ)∈Set.Icc 0 1) (hL z hz)) hL
    (fun z hz => one_quarter (hL z hz))
  have hn := unit_product L hL
  simp only [List.map_id_fun,id_eq] at hq
  rw [square_product,norm_sub_rev] at hh
  change ‖L.prod^2-(L.map (phaseReading (1/2))).prod‖≤_ at hh
  change ‖(L.map (phaseReading (1/4))).prod-L.prod‖≤_ at hq
  have hrep : ‖L.prod^2-L.prod‖=‖L.prod-1‖ := by
    rw [show L.prod^2-L.prod=L.prod*(L.prod-1) by ring,norm_mul,hn,one_mul]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (L.prod^2) ((L.map (phaseReading (1/2))).prod) L.prod
  have h₂ := norm_sub_le_norm_sub_add_norm_sub ((L.map (phaseReading (1/2))).prod) ((L.map (phaseReading (1/4))).prod) L.prod
  rw [hrep] at h₁
  linarith only [h₁,h₂,hh,hq]

#print axioms phase_product_separation
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
