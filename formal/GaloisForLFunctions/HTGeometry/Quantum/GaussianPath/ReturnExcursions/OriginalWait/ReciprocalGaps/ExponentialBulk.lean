import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.BulkEdges
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.TailRank

/-! # Exponentially small missing fraction for the extensive anchor gap -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Filter MeasureTheory Real FirstAscent.ThermodynamicEdges
open scoped Topology Matrix.Norms.L2Operator Classical

/-- On the full path, the rank of the twenty-one truncated disjoint layers
bounds the number of energetic eigenlines in either tail. -/
theorem path_energy_tail {n : ℕ} (u : PathShell n) {B r : ℝ}
    (hB : 0<B) (hu : ‖u‖^2≤B) (hr : 0<r) :
    let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
    ((univ.filter fun j => r< |E j|).card:ℝ) ≤ 42*(2:ℝ)^(n+2)*exp (-((r/42)^2)/(2*B)) := by
  obtain ⟨G,hG,hc⟩ := SpectralGapMass.SpectatorCost.path_generator_tail u hB hu
    (by positivity : 0≤r/42)
  exact (Nat.cast_le.mpr (hermitian_tail_count (isSelfAdjoint_pathHamiltonian u).isHermitian G hr
    (hG.trans_eq (by ring)))).trans hc

/-- Apart from an exponentially small fraction, all eigenstates have a
gap of at least three eighths of the extensive bandwidth to one anchor. -/
theorem gaussian_exponential_partners :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let E := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)).isHermitian.eigenvalues
      let W := physicalWidth ω n
      16≤W ∧ ∃ a, ∃ S : Finset (Fin (n+2) → Bool),
        (∀ j∈S, j≠a ∧ 3*W/8≤|E a-E j|) ∧
        ((univ \ S).card:ℝ) ≤ 42*(2:ℝ)^(n+2)*exp (-c*(n+2:ℕ)) := by
  obtain ⟨d,hd,_,hwidth⟩ := gaussian_energy_density
  obtain ⟨_,B,_,hB,hmass⟩ := gaussian_path_eventual_coefficient_mass
  let b := d/2
  let c := (b/336)^2/(2*B)
  have hb : 0<b := half_pos hd
  refine ⟨c,div_pos (sq_pos_of_pos (by positivity)) (by positivity),?_⟩
  filter_upwards [hwidth,hmass] with ω hw hm
  obtain ⟨m,hmmax⟩ := exists_nat_gt (16/b)
  filter_upwards [hw.eventually_const_lt (half_lt_self hd),hm,eventually_ge_atTop m] with n hn hv hm'
  intro E W
  let N : ℝ := (n+2:ℕ)
  have hN : 0<N := by dsimp only [N]; positivity
  have hbw : b*N<W := (lt_div_iff₀ hN).mp hn
  have hN₁ : (m:ℝ)≤N := by dsimp only [N]; exact_mod_cast (by omega : m≤n+2)
  have h₁ : 16≤W := by
    have hh := (div_lt_iff₀ hb).mp (hmmax.trans_le hN₁)
    linarith only [hh,hbw]
  have hW : 0<W := by linarith only [h₁]
  obtain ⟨a,S,hS,hfast,_⟩ := bulk_partners E (show 0<W from hW)
  refine ⟨h₁,a,S,hfast,?_⟩
  have hset : univ \ S=univ.filter fun j => W/8< |E j| := by
    rw [hS]; ext j; simp only [Finset.mem_sdiff,mem_univ,mem_filter,true_and,not_le]
    rfl
  rw [hset]
  apply (path_energy_tail (pathPauliDisorderShell ω n) (mul_pos hB hN) hv.2
    (by positivity : 0<W/8)).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hs := pow_le_pow_left₀ (mul_nonneg hb.le hN.le) hbw.le 2
  have hr : c*N ≤ (W/8/42)^2/(2*(B*N)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp only [c]
    field_simp [hB.ne']
    nlinarith only [hs]
  change -((W/8/42)^2)/(2*(B*N))≤ -c*N
  rw [neg_div,neg_mul]
  exact neg_le_neg hr

#print axioms path_energy_tail
#print axioms gaussian_exponential_partners
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
