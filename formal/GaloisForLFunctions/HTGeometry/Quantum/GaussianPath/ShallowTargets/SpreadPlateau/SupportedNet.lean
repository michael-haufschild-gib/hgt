import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadPlateau.ImageReconstruction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.Spread
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.PauliParseval

/-!
# A net of the unitaries of spread R

An operator acting on a set S of sites is a combination of the at most 4^|S|
Pauli words supported on S, with coefficients bounded by its norm (Parseval).
Rounding the coefficients to a square grid of mesh γ gives a net of the unit
ball of such operators at precision 4^|S| γ.

A unitary of spread R carries each single-site Pauli matrix to a unit operator
acting on the 2R+1 sites around it. Netting the 3K images and keeping one
unitary per cell gives, by the reconstruction of a unitary from its images, a
net of the unitaries of spread R at precision η up to phases, with at most
((2M+1)²)^(3K·4^(2R+1)) points, M = ⌈4(K+1)4^(2R+1)/η⌉.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
open UntouchedSites TwoSidedCone UntouchedSites.ErrorLaw
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegNet (K : ℕ) : CStarAlgebra (Reg K) where

variable {K : ℕ}

section Grid

/-- The square grid of mesh γ in the box |Re|, |Im| ≤ Mγ. -/
def gridPoints (M : ℕ) (γ : ℝ) : Finset ℂ :=
  ((Icc (-(M:ℤ)) M) ×ˢ (Icc (-(M:ℤ)) M)).image
    fun p => (((p.1:ℝ)*γ:ℝ):ℂ)+(((p.2:ℝ)*γ:ℝ):ℂ)*Complex.I

theorem card_gridPoints_le (M : ℕ) (γ : ℝ) : (gridPoints M γ).card ≤ (2*M+1)^2 := by
  apply card_image_le.trans
  rw [card_product, Int.card_Icc]
  have h : ((M:ℤ)+1-(-(M:ℤ))).toNat = 2*M+1 := by omega
  rw [h, sq]

private theorem round_close {u γ : ℝ} (hγ : 0 < γ) : |u-(round (u/γ):ℝ)*γ| ≤ γ/2 := by
  have h := abs_sub_round (u/γ)
  have e : u-(round (u/γ):ℝ)*γ = γ*(u/γ-round (u/γ)) := by field_simp
  rw [e, abs_mul, abs_of_pos hγ]
  nlinarith only [h, hγ]

private theorem round_mem {u γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 1/γ ≤ M) (hu : |u| ≤ 1) :
    round (u/γ) ∈ Icc (-(M:ℤ)) M := by
  have h := abs_le.mp (abs_sub_round (u/γ))
  have hq : |u/γ| ≤ M := by
    rw [abs_div, abs_of_pos hγ]
    calc |u|/γ ≤ 1/γ := div_le_div_of_nonneg_right hu hγ.le
      _ ≤ M := hM
  have hq' := abs_le.mp hq
  have hlo : -((M:ℝ)+1) < (round (u/γ):ℝ) := by linarith only [h.2, hq'.1]
  have hhi : (round (u/γ):ℝ) < (M:ℝ)+1 := by linarith only [h.1, hq'.2]
  have hlo' : -((M:ℤ)+1) < round (u/γ) := by exact_mod_cast hlo
  have hhi' : round (u/γ) < (M:ℤ)+1 := by exact_mod_cast hhi
  rw [mem_Icc]
  constructor <;> omega

/-- Every complex number of modulus at most one is within γ of the grid. -/
theorem exists_grid_near {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 1/γ ≤ M) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ g ∈ gridPoints M γ, ‖c-g‖ ≤ γ := by
  refine ⟨(((round (c.re/γ):ℝ)*γ:ℝ):ℂ)+(((round (c.im/γ):ℝ)*γ:ℝ):ℂ)*Complex.I,?_,?_⟩
  · exact mem_image.mpr ⟨(round (c.re/γ),round (c.im/γ)),
      mem_product.mpr ⟨round_mem hγ hM ((Complex.abs_re_le_norm c).trans hc),
        round_mem hγ hM ((Complex.abs_im_le_norm c).trans hc)⟩,rfl⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : (c-((((round (c.re/γ):ℝ)*γ:ℝ):ℂ)+(((round (c.im/γ):ℝ)*γ:ℝ):ℂ)*Complex.I)).re =
        c.re-(round (c.re/γ):ℝ)*γ := by simp
    have him : (c-((((round (c.re/γ):ℝ)*γ:ℝ):ℂ)+(((round (c.im/γ):ℝ)*γ:ℝ):ℂ)*Complex.I)).im =
        c.im-(round (c.im/γ):ℝ)*γ := by simp
    rw [hre, him]
    linarith only [round_close (u := c.re) hγ, round_close (u := c.im) hγ]

end Grid

section Supported

/-- The Pauli words acting only on S. -/
def supportedWords (S : Finset (Fin K)) : Finset (Fin K → Option (Fin 3)) :=
  univ.filter fun P => ∀ v, v ∉ S → P v = none

theorem card_supportedWords_le (S : Finset (Fin K)) : (supportedWords S).card ≤ 4^S.card := by
  classical
  have h : (supportedWords S).card ≤ (univ : Finset (S → Option (Fin 3))).card :=
    Finset.card_le_card_of_injOn
    (fun P : Fin K → Option (Fin 3) => fun s : S => P s) (fun _ _ => by simp) (by
      intro P hP Q hQ hPQ
      funext v
      by_cases hv : v ∈ S
      · exact congrFun hPQ ⟨v,hv⟩
      · rw [(mem_filter.mp (Finset.mem_coe.mp hP)).2 v hv, (mem_filter.mp (Finset.mem_coe.mp hQ)).2 v hv])
  rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at h
  simpa using h

theorem pauliCoeff_eq_zero_of_supported {S : Finset (Fin K)} {X : Reg K}
    (hX : IsSiteSupported S X) {P : Fin K → Option (Fin 3)} (hP : P ∉ supportedWords S) :
    pauliCoeff X P = 0 := by
  simp only [supportedWords, mem_filter, mem_univ, true_and, not_forall] at hP
  obtain ⟨v,hv,hPv⟩ := hP
  exact pauliCoeff_eq_zero_of_commute (fun a => commute_spin_of_not_mem hX hv a) hPv

/-- An operator acting on S is the combination of its Pauli coefficients on S. -/
theorem supported_expansion {S : Finset (Fin K)} {X : Reg K} (hX : IsSiteSupported S X) :
    X = ∑ P : supportedWords S, pauliCoeff X P • finitePauliMatrix (P : Fin K → Option (Fin 3)) := by
  conv_lhs => rw [← sum_pauliCoeff_smul X]
  rw [Finset.sum_coe_sort (supportedWords S) (fun P => pauliCoeff X P • finitePauliMatrix P)]
  exact (Finset.sum_subset (subset_univ _) fun P _ hP => by
    rw [pauliCoeff_eq_zero_of_supported hX hP, zero_smul]).symm

theorem norm_pauliCoeff_le (X : Reg K) (P : Fin K → Option (Fin 3)) : ‖pauliCoeff X P‖ ≤ ‖X‖ := by
  have h := le_opNorm_pauliCombination (pauliCoeff X)
  rw [sum_pauliCoeff_smul] at h
  calc ‖pauliCoeff X P‖ = Real.sqrt (‖pauliCoeff X P‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ Q, ‖pauliCoeff X Q‖^2) :=
        Real.sqrt_le_sqrt (single_le_sum (f := fun Q => ‖pauliCoeff X Q‖^2)
          (fun Q _ => by positivity) (mem_univ P))
    _ ≤ ‖X‖ := h

/-- Grid combinations of the Pauli words acting on S. -/
def supportedNet (S : Finset (Fin K)) (M : ℕ) (γ : ℝ) : Finset (Reg K) :=
  (Fintype.piFinset fun _ : supportedWords S => gridPoints M γ).image
    fun g => ∑ P : supportedWords S, g P • finitePauliMatrix (P : Fin K → Option (Fin 3))

theorem card_supportedNet_le (S : Finset (Fin K)) (M : ℕ) (γ : ℝ) :
    (supportedNet S M γ).card ≤ ((2*M+1)^2)^(4^S.card) := by
  apply card_image_le.trans
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe]
  calc (gridPoints M γ).card^(supportedWords S).card ≤ ((2*M+1)^2)^(supportedWords S).card :=
        Nat.pow_le_pow_left (card_gridPoints_le M γ) _
    _ ≤ ((2*M+1)^2)^(4^S.card) := Nat.pow_le_pow_right (by positivity) (card_supportedWords_le S)

/-- The grid combinations are a net of the unit ball of operators acting on S. -/
theorem supportedNet_cover {S : Finset (Fin K)} {M : ℕ} {γ : ℝ} (hγ : 0 < γ) (hM : 1/γ ≤ M)
    {X : Reg K} (hX : IsSiteSupported S X) (hX1 : ‖X‖ ≤ 1) :
    ∃ Y ∈ supportedNet S M γ, ‖X-Y‖ ≤ 4^S.card*γ := by
  have hc (P : supportedWords S) : ∃ g ∈ gridPoints M γ, ‖pauliCoeff X P-g‖ ≤ γ :=
    exists_grid_near hγ hM ((norm_pauliCoeff_le X P).trans hX1)
  choose g hg hgc using hc
  refine ⟨∑ P : supportedWords S, g P • finitePauliMatrix (P : Fin K → Option (Fin 3)),
    mem_image.mpr ⟨g,Fintype.mem_piFinset.mpr hg,rfl⟩,?_⟩
  conv_lhs => rw [supported_expansion hX]
  rw [← sum_sub_distrib]
  calc ‖∑ P : supportedWords S, (pauliCoeff X P • finitePauliMatrix (P : Fin K → Option (Fin 3))-
        g P • finitePauliMatrix (P : Fin K → Option (Fin 3)))‖
      ≤ ∑ P : supportedWords S, ‖pauliCoeff X P • finitePauliMatrix (P : Fin K → Option (Fin 3))-
        g P • finitePauliMatrix (P : Fin K → Option (Fin 3))‖ := norm_sum_le _ _
    _ ≤ ∑ _P : supportedWords S, γ := sum_le_sum fun P _ => by
        rw [← sub_smul, norm_smul, norm_finitePauliMatrix, mul_one]
        exact hgc P
    _ = (supportedWords S).card*γ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ 4^S.card*γ := by
        gcongr
        exact_mod_cast card_supportedWords_le S

end Supported

section SpreadNet

/-- Mesh of the coefficient grid for the net of spread-R unitaries at precision η. -/
def spreadMesh (K R : ℕ) (η : ℝ) : ℕ := ⌈4*((K:ℝ)+1)*4^(2*R+1)/η⌉₊

/-- Cardinality bound of the net of spread-R unitaries. -/
def spreadNetBound (K R : ℕ) (η : ℝ) : ℝ := (((2*spreadMesh K R η+1)^2 : ℕ) : ℝ)^(4^(2*R+1)*(3*K))

/-- One unitary of spread R whose images of the Pauli matrices are within δ of ξ, if any. -/
def spreadRep (R : ℕ) (δ : ℝ) (ξ : Fin K × Fin 3 → Reg K) : Matrix.unitaryGroup (Fin K → Bool) ℂ :=
  open Classical in
  if h : ∃ V : Reg K, V ∈ unitary (Reg K) ∧ HasSpread R V ∧
      ∀ l : Fin K × Fin 3, ‖V*spin l.1 l.2*star V-ξ l‖ ≤ δ then ⟨h.choose,h.choose_spec.1⟩
  else 1

theorem spreadRep_spec {R : ℕ} {δ : ℝ} {ξ : Fin K × Fin 3 → Reg K}
    (h : ∃ V : Reg K, V ∈ unitary (Reg K) ∧ HasSpread R V ∧
      ∀ l : Fin K × Fin 3, ‖V*spin l.1 l.2*star V-ξ l‖ ≤ δ) :
    ∀ l : Fin K × Fin 3, ‖(spreadRep R δ ξ : Reg K)*spin l.1 l.2*star (spreadRep R δ ξ : Reg K)-ξ l‖ ≤ δ := by
  unfold spreadRep
  rw [dif_pos h]
  exact h.choose_spec.2.2

/-- **Net of the unitaries of spread R.** Up to phases, every unitary of spread R
is within η of one of at most spreadNetBound K R η unitaries. -/
theorem exists_spread_net (K R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Matrix.unitaryGroup (Fin K → Bool) ℂ),
      (∀ V : Reg K, V ∈ unitary (Reg K) → HasSpread R V →
        ∃ W ∈ F, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖V-z • (W : Reg K)‖ ≤ η) ∧
      (F.card : ℝ) ≤ spreadNetBound K R η := by
  classical
  obtain ⟨γ,hγdef⟩ : ∃ γ : ℝ, γ = η/(4*((K:ℝ)+1)*4^(2*R+1)) := ⟨_,rfl⟩
  obtain ⟨δ,hδdef⟩ : ∃ δ : ℝ, δ = η/(4*((K:ℝ)+1)) := ⟨_,rfl⟩
  have hK : (0:ℝ) < (K:ℝ)+1 := by positivity
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hδ : 0 ≤ δ := by rw [hδdef]; positivity
  have hM : 1/γ ≤ spreadMesh K R η := by
    rw [hγdef, one_div_div]
    exact Nat.le_ceil _
  have hγδ : (4:ℝ)^(2*R+1)*γ = δ := by
    rw [hγdef, hδdef]
    field_simp
  have hcardS (v : Fin K) : (thicken R {v}).card ≤ 2*R+1 :=
    (card_thicken_le R {v}).trans (by simp)
  refine ⟨(Fintype.piFinset fun l : Fin K × Fin 3 =>
      supportedNet (thicken R {l.1}) (spreadMesh K R η) γ).image (spreadRep R δ),?_,?_⟩
  · intro V hV hs
    have himg (l : Fin K × Fin 3) : ∃ Y ∈ supportedNet (thicken R {l.1}) (spreadMesh K R η) γ,
        ‖V*spin l.1 l.2*star V-Y‖ ≤ δ := by
      have hsupp : IsSiteSupported (thicken R {l.1}) (V*spin l.1 l.2*star V) :=
        hs {l.1} _ (spin_supported l.1 l.2)
      have hn : ‖V*spin l.1 l.2*star V‖ ≤ 1 := by
        rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
          CStarRing.norm_mem_unitary_mul _ hV, norm_spin]
      obtain ⟨Y,hY,hXY⟩ := supportedNet_cover hγ hM hsupp hn
      refine ⟨Y,hY,hXY.trans ?_⟩
      rw [← hγδ]
      gcongr
      · norm_num
      · exact hcardS l.1
    choose ξ hξ hξc using himg
    have hex : ∃ V' : Reg K, V' ∈ unitary (Reg K) ∧ HasSpread R V' ∧
        ∀ l : Fin K × Fin 3, ‖V'*spin l.1 l.2*star V'-ξ l‖ ≤ δ := ⟨V,hV,hs,hξc⟩
    refine ⟨spreadRep R δ ξ,mem_image.mpr ⟨ξ,Fintype.mem_piFinset.mpr hξ,rfl⟩,?_⟩
    have hrep := spreadRep_spec hex
    have hpair : ∀ v a, ‖V*spin v a*star V-(spreadRep R δ ξ : Reg K)*spin v a*
        star (spreadRep R δ ξ : Reg K)‖ ≤ 2*δ := fun v a => by
      calc _ ≤ ‖V*spin v a*star V-ξ (v,a)‖+‖ξ (v,a)-(spreadRep R δ ξ : Reg K)*spin v a*
            star (spreadRep R δ ξ : Reg K)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ+δ := add_le_add (hξc (v,a)) (by rw [norm_sub_rev]; exact hrep (v,a))
        _ = 2*δ := by ring
    obtain ⟨z,hz,hzV⟩ := reconstruct hV (spreadRep R δ ξ).2 (by positivity) hpair
    refine ⟨z,hz,hzV.trans ?_⟩
    rw [hδdef]
    calc 2*((K:ℝ)*(2*(η/(4*((K:ℝ)+1))))) = η*((K:ℝ)/((K:ℝ)+1)) := by field_simp; ring
      _ ≤ η*1 := by
          gcongr
          rw [div_le_one hK]
          linarith only
      _ = η := mul_one η
  · have hnat : ((Fintype.piFinset fun l : Fin K × Fin 3 =>
        supportedNet (thicken R {l.1}) (spreadMesh K R η) γ).image (spreadRep R δ)).card ≤
        ((2*spreadMesh K R η+1)^2)^(4^(2*R+1)*(3*K)) := by
      apply card_image_le.trans
      rw [Fintype.card_piFinset]
      calc ∏ l : Fin K × Fin 3, (supportedNet (thicken R {l.1}) (spreadMesh K R η) γ).card
          ≤ ∏ _l : Fin K × Fin 3, ((2*spreadMesh K R η+1)^2)^(4^(2*R+1)) :=
            prod_le_prod (fun _ _ => Nat.zero_le _) fun l _ =>
              (card_supportedNet_le _ _ _).trans
                (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) (hcardS l.1)))
        _ = ((2*spreadMesh K R η+1)^2)^(4^(2*R+1)*(3*K)) := by
            rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              ← pow_mul, mul_comm K 3]
    unfold spreadNetBound
    exact_mod_cast hnat

end SpreadNet

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
