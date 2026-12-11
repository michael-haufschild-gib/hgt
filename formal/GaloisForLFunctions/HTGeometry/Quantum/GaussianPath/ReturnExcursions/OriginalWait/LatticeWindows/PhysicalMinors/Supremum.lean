import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.PhysicalMinors.RatioWitnesses
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.PhysicalMinors.TransverseMinor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PathBasis

/-! # Global subgroup bounds for a fixed choice of ordered energy gaps -/

namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
open KleinbockMargulis SubgroupRanks CollisionSpacings SpectralJets.OrderedCrossings
noncomputable section

/-- Every rational subgroup reaches the prescribed threshold on a simple
physical spectrum. The coefficient box is common to all subgroups, pivots,
edge selections and horizons with sufficient full covolume. -/
theorem physical_subgroup_witness (n : ℕ) {m k : ℕ}
    {a b : Fin (2^(n+2))} (hab : a ≠ b) (e : Fin (m+1) ≃ {i : Fin (2^(n+2)) // i ≠ a})
    (f : Fin k ↪ Fin m) {s Q : ℝ} (hs : 1 ≤ s) (hQ : 0<Q) (hfull : Q ≤ s^k)
    (hscale : 2*(2:ℝ)^(n+2) ≤ s*((k:ℝ)+1)) (W : Submodule ℚ (Fin (k+1)→ℚ)) :
    let ρ := 1/((k:ℝ)+1)
    ∃ u : PathShell n, (∀ l, |u l| ≤ 1/2) ∧ StrictMono (orderedLevels u) ∧
      ρ ≤ latticeWedgeNorm (windingLattice (ρ/Q) (fun _=>s) (direction (orderedLevels u) b e ∘ f)) W := by
  classical
  intro ρ
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  have hs0 := zero_lt_one.trans_le hs
  obtain ⟨v,hv,hmono⟩ := simple_seed n hab
  by_cases hlarge : k < latticeRank W
  · exact ⟨v,hv,hmono,high_rank_floor hs hQ _ W
      (hfull.trans (pow_le_pow_right₀ hs (by omega)))⟩
  rcases subgroup_dichotomy (ρ/Q) s (div_pos hρ hQ) hs0 (direction (orderedLevels v) b e ∘ f) W with
    h|⟨⟨σ,d,hd,hn⟩,_⟩
  · have ht : ρ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
    exact ⟨v,hv,hmono,(ht.trans (one_le_pow₀ hs)).trans h⟩
  obtain ⟨r,hr,z,w,hw,ht⟩ := transverse_minor W (le_of_not_gt hlarge) σ hd hn
  let R := f ∘ r
  have hi : Function.Injective R := f.injective.comp hr
  have hc := path_charge_ne hab e R hi z w hw
  obtain ⟨u,hu,hord,hgap⟩ := ratio_witness n hab _ _ z w hc
  refine ⟨u,hu,hord,?_⟩
  have hrank : 1 ≤ latticeRank W := Nat.succ_le_of_lt (Nat.zero_le d.val |>.trans_lt d.isLt)
  have hpow : s ≤ s^latticeRank W := le_self_pow₀ hs (Nat.ne_of_gt hrank)
  have hmark : ρ ≤ s*(1/(2*(2:ℝ)^(n+2))) := by
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hscale)
  exact hmark.trans ((mul_le_mul hpow hgap (by positivity) (pow_nonneg hs0.le _)).trans
    (ht (ρ/Q) s hs0.le (direction (orderedLevels u) b e ∘ f)))

/-- The selected-spacing scale reaches the bound even at winding horizon
s^k. In particular, the full-rank condition costs no further factor. -/
theorem all_selected_ranks (n : ℕ) {m k : ℕ} (hm : m+2=2^(n+2)) (hk : k ≤ m)
    {a b : Fin (2^(n+2))} (hab : a ≠ b) (e : Fin (m+1) ≃ {i : Fin (2^(n+2)) // i ≠ a})
    (f : Fin k ↪ Fin m) (W : Submodule ℚ (Fin (k+1)→ℚ)) :
    let ρ := 1/((k:ℝ)+1)
    let s := 4*(m:ℝ)/((k:ℝ)+1)
    ∃ u : PathShell n, (∀ l, |u l| ≤ 1/2) ∧ StrictMono (orderedLevels u) ∧
      ρ ≤ latticeWedgeNorm (windingLattice (ρ/s^k) (fun _=>s) (direction (orderedLevels u) b e ∘ f)) W := by
  intro ρ s
  have hdim : 4 ≤ 2^(n+2) := by rw [pow_add]; have := Nat.two_pow_pos n; omega
  have hd : 0<(k:ℝ)+1 := by positivity
  have hs : 1 ≤ s := (one_le_div hd).mpr (by exact_mod_cast (show k+1 ≤ 4*m by omega))
  have hh : 2*(2:ℝ)^(n+2) ≤ s*((k:ℝ)+1) := by
    dsimp only [s]
    rw [div_mul_cancel₀ _ hd.ne']
    exact_mod_cast (show 2*2^(n+2) ≤ 4*m by omega)
  exact physical_subgroup_witness n hab e f hs (pow_pos (zero_lt_one.trans_le hs) k) le_rfl hh W

#print axioms physical_subgroup_witness
#print axioms all_selected_ranks
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
