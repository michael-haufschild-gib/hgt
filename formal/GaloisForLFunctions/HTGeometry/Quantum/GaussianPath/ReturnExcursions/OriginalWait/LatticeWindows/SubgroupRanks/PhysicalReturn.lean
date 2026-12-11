import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.SharpFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.SmallEdges
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.MarkingFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PhysicalReturn

/-! # High-rank winding tests at the first affordable spectral coincidence -/
open Finset Set Filter MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
open EmptyVisitFlux SharpOccupation CollisionSpacings KleinbockMargulis
noncomputable section

/-- A selected family fits one transverse scale. At winding horizon
2^k, ranks j with p(j−1)≥k satisfy the test for every shear. -/
def SelectedWindingTests {I : Type*} (w : I→ℝ) (m k p : ℕ) (z : ℝ) : Prop :=
  let ρ := 1/((k:ℝ)+1)
  let s := 4*(m:ℝ)/((k:ℝ)+1)
  ∃ a b : I, w b<w a ∧ ∃ n : ℤ, 0<n ∧ (n:ℝ)=z*(w a-w b) ∧
    ∃ e : Fin (m+1)≃{i : I // i≠a}, ∃ f : Fin k ↪ Fin m,
      LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b e)) ∧
      ∃ q : Fin k→ℤ, (∀ i, s*((n:ℝ)*direction w b e (f i)-q i)∈Icc (0:ℝ) ρ) ∧
        ∀ y : Fin k→ℝ, ∀ W : Submodule ℚ (Fin (k+1)→ℚ),
          (k ≤ p*(latticeRank W-1) ∨ (∀ v∈intPoints W, v 0=0)) →
            ρ ≤ latticeWedgeNorm (windingLattice (ρ/(2:ℝ)^k) (fun _=>s) y) W

/-- Select any prescribed rank and expansion exponent permitted by the residual sum. -/
theorem select_winding_tests {I : Type*} {w : I→ℝ} {m k p : ℕ} {r z : ℝ}
    (hm : 0 < m) (hsel : k ≤ 3*m/4) (hscale : (2:ℝ)^p ≤ 4*(m:ℝ)/((k:ℝ)+1))
    (hr : r ≤ 1/20) (h : HasWindingBox w m r z) : SelectedWindingTests w m k p z := by
  classical
  unfold SelectedWindingTests
  intro ρ s
  obtain ⟨a,b,hg,n,hn,hz,e,hind,q,hd,hs,_⟩ := h
  let d (i : Fin m) := (n:ℝ)*direction w b e i-q i
  let S := univ.filter (fun i : Fin m => 4*(m:ℝ)*d i ≤ 1)
  have hc : 4*m ≤ 5*S.card := (four_fifths_small hm d hd (hs.trans hr)).1
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (s:=S) (show k ≤ S.card by omega)
  let f := (T.orderEmbOfFin hT).toEmbedding
  have hk : 0<(k:ℝ)+1 := by positivity
  have hs1 : 1 ≤ s := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hscale
  refine ⟨a,b,hg,n,hn,hz,e,f,hind,fun i=>q (f i),?_,?_⟩
  · intro i
    have hgood := hTS (T.orderEmbOfFin_mem hT i)
    have he : 4*(m:ℝ)*d (f i) ≤ 1 := (mem_filter.mp hgood).2
    refine ⟨mul_nonneg (zero_le_one.trans hs1) (hd _),?_⟩
    change 4*(m:ℝ)/((k:ℝ)+1)*d (f i) ≤ 1/((k:ℝ)+1)
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hk]
    exact he
  · intro y W h
    rcases h with hW|hW
    · apply high_rank_floor hs1 (by positivity)
      calc (2:ℝ)^k ≤ 2^(p*(latticeRank W-1)) := pow_le_pow_right₀ (by norm_num) hW
           _ = (2^p)^(latticeRank W-1) := pow_mul ..
           _ ≤ _ := pow_le_pow_left₀ (by positivity) hscale _
    · have hρ : ρ ≤ 1 := (div_le_one hk).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
      exact (hρ.trans (one_le_pow₀ hs1)).trans (vertical_floor
        (div_pos (one_div_pos.mpr hk) (by positivity)) (zero_lt_one.trans_le hs1) y W hW)

/-- On the same Gaussian prefix as the original crossing and scalar fit,
the first affordable collision supplies the selected spacing tests. -/
theorem gaussian_original_subgroup_tests :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (i : Fin K→Bool) := -H.2.isHermitian.eigenvalues i/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      let r := physicalArc (1/10)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ z, IsLeast {t | σ ≤ t ∧ orbitCircuitDistance H 0 t ≤ 1/10 ∧ ¬Function.Injective (flow w t)} z ∧
          v ≤ z ∧ (z-v)*(circuitHamiltonianSpectralWidth H/(2*π)) ≤ 2*r ∧ let m := 2^K-2
            SelectedWindingTests w m (3*m/4) 2 z ∧ SelectedWindingTests w m (2^(K/2)) (K/2) z := by
  filter_upwards [gaussian_original_full_winding_box] with ω h
  filter_upwards [h] with k hk
  intro K H w P r
  obtain ⟨σ,hσ,hcross,hpre,hh⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro v
  obtain ⟨z,hz,hvz,hdelay,hbox⟩ := hh
  have hD : 2<2^K := by dsimp only [K]; rw [pow_add]; have := Nat.two_pow_pos k; omega
  have he : (1/10:ℝ)<sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr := (ShortTimeProducts.physical_arc_bounds (by norm_num : (0:ℝ)<1/10) he).2
  refine ⟨z,hz,hvz,hdelay,?_⟩
  intro m
  have hm : 0 < m := by dsimp only [m]; omega
  have harc : r ≤ 1/20 := by change physicalArc (1/10) ≤ 1/20; linarith only [hr]
  constructor
  · apply select_winding_tests hm le_rfl _ harc hbox
    apply (le_div_iff₀ (by positivity)).mpr
    have hle : (3*m/4:ℕ)+1 ≤ m := by omega
    have hh : ((3*m/4:ℕ):ℝ)+1 ≤ m := by exact_mod_cast hle
    linarith only [hh]
  · let l : ℕ := 2^(K/2)
    have hK : 3 ≤ K := by dsimp only [K]; omega
    have hl : 2 ≤ l := by
      change 2^1 ≤ 2^(K/2)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsq : l*l ≤ 2^K := by
      change 2^(K/2)*2^(K/2) ≤ 2^K
      rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlarge : 8 ≤ 2^K := by
      change 2^3 ≤ 2^K
      exact Nat.pow_le_pow_right (by decide) hK
    have hms : m+2=2^K := by dsimp only [m]; omega
    have h2l : 2*l ≤ 2^K := (Nat.mul_le_mul_right l hl).trans hsq
    have hsel : l ≤ 3*m/4 := by omega
    apply select_winding_tests hm hsel _ harc hbox
    apply (le_div_iff₀ (by positivity)).mpr
    have hbound : l*(l+1) ≤ 4*m := by rw [Nat.mul_add,Nat.mul_one]; omega
    change ((2:ℝ)^(K/2))*((l:ℝ)+1) ≤ 4*(m:ℝ)
    exact_mod_cast hbound

#print axioms gaussian_original_subgroup_tests
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
