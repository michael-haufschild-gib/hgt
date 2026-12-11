import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.ShearMinors

/-! # Subgroup ranks requiring a family estimate in a winding lattice -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
open KleinbockMargulis
noncomputable section

private theorem nonzero_minor {k : ℕ} (W : Submodule ℚ (Fin (k+1)→ℚ)) :
    ∃ τ, plucker (latticeBasis W) τ≠0 := by
  obtain ⟨τ,h⟩ := exists_plucker_ne_zero (latticeBasis_linearIndependent W)
  exact ⟨τ,fun hz => h (by rw [plucker_intToRat,hz]; rfl)⟩

private theorem axis_product {k j : ℕ} (a s : ℝ) (τ : Fin j→Fin (k+1))
    (hτ : Function.Injective τ) {b : Fin j} (hb : τ b=0) :
    (∏ i, Fin.cons (α:=fun _ => ℝ) a (fun _ : Fin k => s) (τ i))=a*s^(j-1) := by
  classical
  have hw (i : Fin j) : Fin.cons (α:=fun _ => ℝ) a (fun _ : Fin k => s) (τ i)=if i=b then a else s := by
    by_cases he : i=b
    · simp [he,hb]
    · have hh : τ i ≠ 0 := fun h => he (hτ (h.trans hb.symm))
      obtain ⟨u,hu⟩ := Fin.exists_succ_eq.mpr hh
      simp [←hu,he]
  rw [Finset.prod_congr rfl (fun i _ => hw i),←Finset.mul_prod_erase univ _ (mem_univ b)]
  have hout : ∀ i∈univ.erase b, (if i=b then a else s)=s := fun i hi => if_neg (mem_erase.mp hi).1
  simp only [ite_true,Finset.prod_congr rfl hout,prod_const,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin]

/-- For any rational subgroup either a purely transverse minor survives
unchanged, or a minor containing the winding axis does. Their respective
lower bounds are s^j and a s^(j−1), independent of the frequencies. -/
theorem subgroup_dichotomy {k : ℕ} (a s : ℝ) (ha : 0<a) (hs : 0<s) (y : Fin k→ℝ)
    (W : Submodule ℚ (Fin (k+1)→ℚ)) :
    let j := latticeRank W
    let h := latticeWedgeNorm (windingLattice a (fun _ => s) y) W
    s^j≤h ∨ ((∃ (τ : Fin j→Fin (k+1)) (b : Fin j), τ b=0 ∧ plucker (latticeBasis W) τ≠0) ∧ a*s^(j-1)≤h) := by
  classical
  intro j h
  let V := latticeBasis W
  have bound (τ : Fin j→Fin (k+1)) (hne : plucker V τ≠0)
      (hinv : plucker (fun i => shearVector y (V i)) τ=((plucker V τ:ℤ):ℝ)) :
      (∏ b, Fin.cons (α:=fun _ => ℝ) a (fun _ : Fin k => s) (τ b)) ≤ h := by
    have hp : (0:ℝ)≤∏ b,Fin.cons (α:=fun _ => ℝ) a (fun _ : Fin k=>s) (τ b) := by
      apply prod_nonneg
      intro b _
      induction τ b using Fin.cases with
      | zero => exact ha.le
      | succ l => exact hs.le
    have hZ : (1:ℝ)≤|((plucker V τ:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hh := le_wedgeNorm (fun b => (windingLattice a (fun _=>s) y).mulVec (intToReal (V b))) τ
    rw [scaled_plucker,hinv,abs_mul,abs_of_nonneg hp] at hh
    exact (le_mul_of_one_le_right hp hZ).trans hh
  by_cases hp : ∃ (τ : Fin j→Fin (k+1)) (b : Fin j), τ b=0 ∧ plucker V τ≠0
  · obtain ⟨τ,b,hb,hn⟩ := hp
    have hinj : Function.Injective τ := by
      intro i i' he
      by_contra hne
      exact hn (Matrix.det_zero_of_column_eq hne (fun _ => by simp [he]))
    have hh := bound τ hn (pivot_minor y V τ hb)
    exact Or.inr ⟨⟨τ,b,hb,hn⟩,(axis_product a s τ hinj hb).symm.trans_le hh⟩
  · obtain ⟨τ,hτ⟩ := nonzero_minor W
    change plucker V τ≠0 at hτ
    have hz (b : Fin j) : plucker V (Function.update τ b 0)=0 := by
      by_contra hn
      exact hp ⟨_,b,Function.update_self ..,hn⟩
    have hh := bound τ hτ (by rw [shear_plucker]; simp [hz])
    have hw (b : Fin j) : Fin.cons (α:=fun _ => ℝ) a (fun _ : Fin k=>s) (τ b)=s := by
      have hn : τ b≠0 := fun he => hp ⟨τ,b,he,hτ⟩
      obtain ⟨u,hu⟩ := Fin.exists_succ_eq.mpr hn
      simp [←hu]
    exact Or.inl (by simpa only [hw,prod_const,card_univ,Fintype.card_fin] using hh)

/-- A subgroup with identically zero winding projection expands by
at least s per independent direction at every shear parameter. -/
theorem vertical_floor {k : ℕ} {a s : ℝ} (ha : 0<a) (hs : 0<s) (y : Fin k→ℝ)
    (W : Submodule ℚ (Fin (k+1)→ℚ)) (hv : ∀ v∈intPoints W, v 0=0) :
    s^latticeRank W ≤ latticeWedgeNorm (windingLattice a (fun _=>s) y) W := by
  rcases subgroup_dichotomy a s ha hs y W with h|⟨⟨τ,b,hb,hn⟩,_⟩
  · exact h
  · exfalso
    apply hn
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro i
    change latticeBasis W i (τ b)=0
    rw [hb]
    exact hv _ (latticeBasis_mem W i)

/-- With reciprocal-rank marking radius and winding scale ρ/Q, ranks j
satisfying Q≤s^(j−1) already meet the subgroup lower bound pointwise. -/
theorem high_rank_floor {k : ℕ} {s Q : ℝ} (hs : 1≤s) (hQ : 0<Q) (y : Fin k→ℝ)
    (W : Submodule ℚ (Fin (k+1)→ℚ)) (hrank : Q≤s^(latticeRank W-1)) :
    let ρ := 1/((k:ℝ)+1)
    ρ≤latticeWedgeNorm (windingLattice (ρ/Q) (fun _=>s) y) W := by
  intro ρ
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  rcases subgroup_dichotomy (ρ/Q) s (div_pos hρ hQ) (zero_lt_one.trans_le hs) y W with h|⟨_,h⟩
  · have hm : ρ≤1 := (div_le_one (by positivity : 0<(k:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
    exact (hm.trans (one_le_pow₀ hs)).trans h
  · calc ρ = ρ/Q*Q := (div_mul_cancel₀ _ hQ.ne').symm
         _ ≤ ρ/Q*s^(latticeRank W-1) := mul_le_mul_of_nonneg_left hrank (div_pos hρ hQ).le
         _ ≤ _ := h

#print axioms subgroup_dichotomy
#print axioms vertical_floor
#print axioms high_rank_floor
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
