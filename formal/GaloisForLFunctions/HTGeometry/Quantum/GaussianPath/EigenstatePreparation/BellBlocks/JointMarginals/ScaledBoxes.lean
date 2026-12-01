import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.GaussianDimers

/-! # Guarded dimers at prescribed physical energy scales -/

open Filter MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open private target box_error from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.GaussianDimers
noncomputable section
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Reg (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- The same draw in energy units s. -/
def inUnits (ω : PathPauliDisorder) (s : ℝ) : PathPauliDisorder := fun x => ω x/s

theorem hamiltonian_inUnits (ω : PathPauliDisorder) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    pathHamiltonian (pathPauliDisorderShell ω n)=
      (s:ℂ) • pathHamiltonian (pathPauliDisorderShell (inUnits ω s) n) := by
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro l _
  rw [smul_smul]
  congr 1
  have h (x : ℕ × PathPauliDirections) : ω x=s*inUnits ω s x := by
    unfold inUnits
    rw [mul_comm,div_mul_cancel₀ _ hs.ne']
  rcases l with ⟨v,a⟩ | ⟨e,ab⟩
  · exact_mod_cast h (v.val,.inl a)
  · exact_mod_cast h (e.val,.inr ab)

/-- A Gaussian prefix contains a guarded XX+2ZZ dimer at any fixed
positive scale, even after observing the draw and forbidding cK wires. -/
theorem gaussian_guarded_scale (s δ : ℝ) (hs : 0 < s) (hδ : 0<δ) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ F : Finset (Fin (n+2)), (F.card:ℝ)<c*(n+2) → ∃ e : Fin (n+1),
        e.castSucc∉F ∧ e.succ∉F ∧
          let u := pathPauliDisorderShell (inUnits ω s) n
          ‖dimerModel u e-pathHamiltonian u‖≤δ := by
  let η := δ/42
  have hη : 0<η := div_pos hδ (by norm_num)
  obtain ⟨p,hp,h⟩ := gaussian_untouched_boxes (by decide : 0<3) (fun x => s*target x)
    (s*η) (mul_pos hs hη)
  refine ⟨p/6,by positivity,?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (3*N+8)] with n hn
  intro F hF
  let m := (n+1)/3
  have hm : N ≤ m := by dsimp only [m]; omega
  have hsize : (n:ℝ)+2≤6*m := by
    exact_mod_cast (show n+2≤6*m by dsimp only [m]; omega)
  let G := F.image Fin.val
  have hG : (G.card:ℝ)<p*m := by
    have hg : (G.card:ℝ)≤F.card := by exact_mod_cast card_image_le (s:=F) (f:=Fin.val)
    linarith only [hg,hF,mul_le_mul_of_nonneg_left hsize (div_nonneg hp.le (by norm_num : (0:ℝ)≤6))]
  obtain ⟨k,hk,hout,hbox⟩ := hN m hm G hG
  let e : Fin (n+1) := ⟨3*k+1,by dsimp only [m] at hk; omega⟩
  have hsite (v : Fin (n+2)) (r : Fin 3) (hv : v.val=3*k+r.val) : v∉F := fun hvF =>
    hout r (mem_image.mpr ⟨v,hvF,hv⟩)
  refine ⟨e,hsite e.castSucc 1 rfl,hsite e.succ 2 (by change 3*k+1+1=3*k+2; omega),?_⟩
  have hnorm (x : Fin 3 × PathPauliDirections) :
      |inUnits ω s (3*k+x.1.val,x.2)-target x|≤η := by
    change |ω _/s-target x|≤η
    rw [div_sub' hs.ne',abs_div,abs_of_pos hs,div_le_iff₀ hs]
    simpa only [mul_comm] using hbox x
  have hlocal := dimer_replacement_error (pathPauliDisorderShell (inUnits ω s) n) e hη.le
    (box_error (inUnits ω s) n k e rfl hnorm)
  exact hlocal.trans_eq (by dsimp only [η]; ring)

#print axioms gaussian_guarded_scale
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
