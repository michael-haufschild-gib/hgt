import GaloisForLFunctions.HTGeometry.CauchyBinet

/-! # Selecting rows after an exceptional population is removed

Interpret the determinant of the temperature averages as an
expectation over independent spectral indices. Losing mass δ
at each temperature costs at most qδ times a minor bound. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {q : ℕ}

def averageMatrix (p : Fin q → J → ℝ) (M : J → Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => ∑ x, p i x*M x j

def rows (M : J → Fin q → ℝ) (f : Fin q → J) :=
  Matrix.of fun i j => M (f i) j

def product (p : Fin q → J → ℝ) (f : Fin q → J) := ∏ i, p i (f i)

omit [DecidableEq J] in
theorem mean_det (p : Fin q → J → ℝ) (M : J → Fin q → ℝ) :
    (averageMatrix p M).det = ∑ f : Fin q → J, product p f * (rows M f).det := by
  rw [det_eq_sum_perm_row]
  simp only [averageMatrix,Matrix.of_apply]
  have he (σ : Equiv.Perm (Fin q)) : (∏ i, ∑ x, p i x*M x (σ i)) =
      ∑ f : Fin q → J, ∏ i, p i (f i) * M (f i) (σ i) := by
    exact Fintype.prod_sum (κ:=fun _ => J) (fun i x => p i x*M x (σ i))
  simp only [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [det_eq_sum_perm_row,mul_sum]
  exact sum_congr rfl fun σ _ => by
    rw [prod_mul_distrib,mul_left_comm]
    rfl

omit [DecidableEq J] in
theorem product_mean (p : Fin q → J → ℝ) (hs : ∀ i, ∑ x, p i x=1) :
    ∑ f, product p f=1 := by
  rw [show product p=(fun f => ∏ i, p i (f i)) from rfl,←Fintype.prod_sum
    (κ:=fun _ => J) p]
  simp only [hs,prod_const_one]

omit [DecidableEq J] in
theorem marginal (p : Fin q → J → ℝ) (hs : ∀ i, ∑ x, p i x=1)
    (i : Fin q) (g : J → ℝ) :
    (∑ f, product p f * g (f i))=∑ x, p i x*g x := by
  let a (j : Fin q) (x : J) := p j x*(if i=j then g x else 1)
  have h (j) : ∑ x, a j x=if i=j then ∑ x, p j x*g x else 1 := by
    by_cases h : i=j
    · simp only [a,if_pos h]
    simp only [a,if_neg h,mul_one,hs]
  have he := Fintype.prod_sum (κ:=fun _ => J) a
  simp only [h] at he
  rw [Fintype.prod_ite_eq] at he
  simp only [a,prod_mul_distrib,Fintype.prod_ite_eq] at he
  exact he.symm

def capacity (q : ℕ) : ℝ := q.factorial*2^q

theorem det_cap {A : Matrix (Fin q) (Fin q) ℝ} (h : ∀ i j, |A i j|≤2) :
    |A.det|≤capacity q := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  have he (σ : Equiv.Perm (Fin q)) :
      |((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i, A (σ i) i| ≤ 2^q := by
    have hs : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
    rw [abs_mul,hs,one_mul,abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  refine (sum_le_sum fun σ _ => he σ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,capacity]

private theorem defect (S : Finset J) (p : Fin q → J → ℝ)
    (hs : ∀ i, ∑ x, p i x=1) {δ : ℝ}
    (hd : ∀ i, ∑ x ∈ Sᶜ, p i x ≤ δ) :
    ∑ f, product p f * ∑ i, (if f i∈S then (0:ℝ) else 1) ≤ q*δ := by
  classical
  simp only [mul_sum]
  rw [sum_comm]
  have he (i : Fin q) :
      ∑ f, product p f * (if f i∈S then (0:ℝ) else 1) ≤ δ := by
    rw [marginal p hs i (fun x => if x∈S then 0 else 1)]
    have h (x : J) : p i x * (if x∈S then 0 else 1) =
        if x∈Sᶜ then p i x else 0 := by
      by_cases hx : x∈S <;> simp [hx]
    simp_rw [h]
    rw [←sum_filter]
    have hh : univ.filter (·∈Sᶜ)=Sᶜ := by ext;simp
    rw [hh]
    exact hd i
  exact (sum_le_sum fun i _ => he i).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem select_rows (S : Finset J) (p : Fin q → J → ℝ) (M : J → Fin q → ℝ)
    (hp : ∀ i x, 0≤p i x) (hs : ∀ i, ∑ x, p i x=1)
    (hm : ∀ x j, |M x j|≤2) {δ τ : ℝ} (hτ : 0≤τ)
    (hd : ∀ i, ∑ x ∈ Sᶜ, p i x ≤ δ)
    (h : τ+(q*δ)*capacity q < |(averageMatrix p M).det|) :
    ∃ f, (∀ i, f i∈S) ∧ τ < |(rows M f).det| := by
  classical
  let b (f : Fin q → J) (i : Fin q) := if f i∈S then (0:ℝ) else 1
  have hc : 0≤capacity q := by unfold capacity;positivity
  by_contra! hn
  have bound (f : Fin q → J) :
      |(rows M f).det|≤τ+(∑ i, b f i)*capacity q := by
    by_cases hf : ∀ i, f i∈S
    · simp only [b,if_pos (hf _),sum_const_zero,zero_mul,add_zero]
      exact hn f hf
    push Not at hf
    obtain ⟨j,hj⟩ := hf
    have he : 1 ≤ ∑ i, b f i := by
      have h₁ : b f j=1 := if_neg hj
      exact h₁.symm.le.trans (single_le_sum (f:=b f) (fun _ _ => by unfold b;split <;>norm_num)
        (mem_univ j))
    exact (det_cap (A:=rows M f) fun i j => hm (f i) j).trans
      ((le_mul_of_one_le_left hc he).trans (le_add_of_nonneg_left hτ))
  apply h.not_ge
  rw [mean_det]
  apply (abs_sum_le_sum_abs ..).trans
  have hb (f : Fin q → J) : |product p f*(rows M f).det| ≤
      product p f*τ+(product p f*∑ i, b f i)*capacity q := by
    have hh : 0≤product p f := prod_nonneg fun i _ => hp i _
    rw [abs_mul,abs_of_nonneg hh,mul_assoc (product p f),←mul_add]
    exact mul_le_mul_of_nonneg_left (bound f) hh
  apply (sum_le_sum fun f _ => hb f).trans
  rw [sum_add_distrib,←sum_mul,←sum_mul,product_mean p hs,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (defect S p hs hd) hc)

#print axioms select_rows

/-- Solve for each column separately so the control varies
linearly with the required list of phase shifts. -/
def inverseAction (M : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) :=
  M.det⁻¹ • M.cramer v

theorem action {M : Matrix (Fin q) (Fin q) ℝ} (h : M.det≠0) (v : Fin q → ℝ) :
    M *ᵥ inverseAction M v=v := by
  rw [inverseAction,Matrix.mulVec_smul,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
    inv_smul_smul₀ h]

theorem action_odd (M : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) :
    inverseAction M (-v)= -inverseAction M v := by
  rw [inverseAction,inverseAction,map_neg,smul_neg]

theorem action_continuous (M : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (inverseAction M) :=
  (M.cramer.continuous_of_finiteDimensional).const_smul _

theorem action_bound {M : Matrix (Fin q) (Fin q) ℝ} (hm : ∀ i j, |M i j|≤2)
    {τ : ℝ} (hτ : 0<τ) (hd : τ ≤ |M.det|) {v : Fin q → ℝ} (hv : ∀ j, |v j|≤2)
    (j : Fin q) : |inverseAction M v j| ≤ capacity q/τ := by
  have hl : |(M.updateCol j v).det|≤capacity q := by
    apply det_cap
    intro a b
    by_cases h : b=j
    · subst b;simpa using hv a
    simpa [Matrix.updateCol_apply,h,h.symm] using hm a b
  rw [inverseAction,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    Matrix.cramer_apply,inv_mul_eq_div]
  exact div_le_div₀ (by unfold capacity;positivity) hl hτ hd

#print axioms action
#print axioms action_bound

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
