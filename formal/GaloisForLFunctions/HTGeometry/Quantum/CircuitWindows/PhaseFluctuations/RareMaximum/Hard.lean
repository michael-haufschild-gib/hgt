import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Signal
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Volume
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Size
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Flat
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover

/-! # A hard sign on a flat frame

The radius of a single compressed matrix tube is strictly below one.
A finite operator net counts all words and every global phase. -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
open SharpOccupation SharpOccupation.UnitaryBalls
open private phase_near gridPhase from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
noncomputable section

abbrev Lab (K : ℕ) := Fin K → Bool
abbrev Op (K : ℕ) := Matrix (Lab K) (Lab K) ℂ
abbrev Group (K : ℕ) := Bool × Fin (copies K)
abbrev Form (K : ℕ) := Lab K ≃ Group K × Fin (width K)

variable {K : ℕ}

theorem exists_form (hK : 128 ≤ K) : Nonempty (Form K) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp only [Lab,Group,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    flat_dimension hK]

private theorem net (K s : ℕ) :
    ∃ (A : Type) (_hA : Fintype A) (W : A → Op K),
      (Fintype.card A:ℝ) ≤ entropy K s ∧
      ∀ Z : Op K, HasProjectiveCircuitApproximation K (101/1000) s Z →
        ∃ i, ‖Z-W i‖ ≤ 53/500 := by
  obtain ⟨F,hF,hcard⟩ := exists_budget_net K s (1/400) (by norm_num)
  let A := Fin 4096 × ↥F
  let W (p : A) := gridPhase p.1 • (p.2.val:Op K)
  refine ⟨A,inferInstance,W,?_,?_⟩
  · simp only [A,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,
      Nat.cast_ofNat,entropy]
    exact mul_le_mul_of_nonneg_left hcard (by norm_num)
  rintro Z ⟨c,hc,C,hC,hz⟩
  obtain ⟨V,hV,hv⟩ := hF C hC
  obtain ⟨i,hi⟩ := phase_near (by norm_num : 0 < 4096) c hc
  have h : ‖Z-c • (V:Op K)‖ ≤ 101/1000+1/400 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (c • (C.eval:Op K)) _).trans
    rw [←smul_sub,norm_smul,hc,one_mul]
    exact add_le_add hz hv
  refine ⟨(i,⟨V,hV⟩),?_⟩
  change ‖Z-gridPhase i • (V:Op K)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c • (V:Op K)) _).trans
  rw [←sub_smul,norm_smul,CStarRing.norm_of_mem_unitary V.2,mul_one]
  apply (add_le_add h hi).trans
  rw [Nat.cast_ofNat]
  linarith only [Real.pi_lt_four]

/-- One rotation is easy on every weakly compressed phase but hard
on the sign separating the two sets of blocks. -/
theorem hard_sign (hK : 128 ≤ K) (q : Form K) :
    ∃ V : unitaryGroup (Lab K) ℂ,
      (¬HasProjectiveCircuitApproximation K (101/1000) (price K)
        ((V:Op K)*diagonal (signEntry q)*star (V:Op K))) ∧
      ∀ D : Op K, ‖D‖ ≤ 1 → ‖(flat q)ᴴ*D*flat q‖ ≤ 1/32 →
        ‖(V:Op K)*D*star (V:Op K)-D‖ ≤ 99/1000 := by
  have hw : 0 < width K := by unfold width; positivity
  have hr : 0 < copies K := by unfold copies; positivity
  letI : Nonempty (Fin (copies K)) := ⟨⟨0,hr⟩⟩
  let U := flat q
  let L := wing U false
  let R := wing U true
  let Z := diagonal (signEntry q)
  have hU : Uᴴ*U=1 := flat_gram q hw
  have hL : Lᴴ*L=1 := wing_gram hU _
  have hR : Rᴴ*R=1 := wing_gram hU _
  have hlr : Lᴴ*R=0 := wing_cross hU
  have hz : ‖Z‖ ≤ 1 := by
    rw [show Z = diagonal (signEntry q) from rfl,l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (sign_norm q i).le
  obtain ⟨A,hA,W,hW,hnet⟩ := net K (price K)
  have hvol := (mul_le_mul_of_nonneg_right hW (by positivity :
    0 ≤ (3/4:ℝ)^(copies K*copies K*2))).trans_lt (net_price hK)
  obtain ⟨X,hx,hmiss⟩ := uncovered (fun i => readCorner L R Z (W i)) hvol
  let H := bridge L R X
  have hH : IsSelfAdjoint H := bridge_self ..
  refine ⟨⟨unitaryEvolution H angle,unitaryEvolution_mem_unitary hH _⟩,?_,?_⟩
  · intro h
    obtain ⟨i,hi⟩ := hnet _ h
    exact (hmiss i).not_ge (corner_resolution hL hR hlr (sign_left q) (sign_right q) hz hx hi)
  · intro D hd hc
    have hp := wing_proj hU
    have hs := bridge_supported hp.isSelfAdjoint (wing_range hU false) (wing_range hU true) X
    exact small_rotation H D _ hH (bridge_norm hL hR hlr hx) hd hp hs.1 hs.2
      ((proj_bound hU _).trans hc)

#print axioms hard_sign
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
