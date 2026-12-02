import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.EnergyRotation.WeakOnsite
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncidentPauliTerms

/-! # Passive sites with controlled incident couplings -/

open Finset MeasureTheory Filter Real
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
noncomputable section
variable {n : ℕ}

private def ends : PathLabel n → Finset (Fin (n+2))
  | .inl (i,_) => {i}
  | .inr (e,_) => {e.castSucc,e.succ}

private theorem mem_ends (i : Fin (n+2)) (l : PathLabel n) (hi : pathIncident i l) : i∈ends l := by
  rcases l with ⟨v,a⟩|⟨e,ab⟩
  · exact mem_singleton.mpr (show v=i from hi).symm
  · rcases (show e.castSucc=i ∨ e.succ=i from hi) with rfl|rfl <;> simp [ends]

open scoped Classical in
private def large (u : PathShell n) (M : ℝ) := univ.filter (fun l => M < |u l|)

private theorem large_site_count (u : PathShell n) {M : ℝ} (hM : 0≤M) :
    (((large u M).biUnion ends).card:ℝ)*M^2 ≤ 2*‖u‖^2 := by
  classical
  let L := large u M
  have hcard : (L.biUnion ends).card≤2*L.card := by
    apply card_biUnion_le.trans
    have he (l : PathLabel n) : (ends l).card≤2 := by
      rcases l with ⟨i,a⟩|⟨e,ab⟩
      · simp [ends]
      · exact card_le_two
    calc
      _ ≤ ∑ _l∈L, (2:ℕ) := sum_le_sum fun l _ => he l
      _ = 2*L.card := by simp [Nat.mul_comm]
  have hsum : (L.card:ℝ)*M^2≤‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ _l∈L, M^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ l∈L, u l^2 := sum_le_sum fun l hl =>
        (pow_le_pow_left₀ hM (show M < |u l| from (mem_filter.mp hl).2).le 2).trans_eq (sq_abs (u l))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun l _ _ => sq_nonneg _)
  have hc : ((L.biUnion ends).card:ℝ)≤2*(L.card:ℝ) := by exact_mod_cast hcard
  change ((L.biUnion ends).card:ℝ)*M^2 ≤ _
  calc
    _ ≤ (2*(L.card:ℝ))*M^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum zero_le_two

/-- With any prescribed fractional loss, all remaining sites carry a
longitudinal field above a fixed cutoff and have bounded incident terms. -/
theorem gaussian_good_sites {η : ℝ} (hη : 0<η) :
    ∃ a>0, ∃ M>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∃ G : Finset (Fin (n+2)), (Gᶜ.card:ℝ)≤η*(n+2:ℕ) ∧
        ∀ i∈G, a≤|u (.inl (i,2))| ∧ ∀ l∈pathIncidentLabels i, |u l|≤M := by
  classical
  obtain ⟨a,ha,hweak⟩ := EnergyRotation.weak_onsite_density (half_pos hη)
  obtain ⟨_,b,_,hb,hmass⟩ := gaussian_path_eventual_coefficient_mass
  let M := sqrt (4*b/η)
  have hM : 0<M := sqrt_pos.mpr (by positivity)
  have hscale : M^2*η=4*b := by rw [show M^2=4*b/η from sq_sqrt (by positivity),div_mul_cancel₀ _ hη.ne']
  refine ⟨a,ha,M,hM,?_⟩
  filter_upwards [hweak,hmass] with ω hw hm
  filter_upwards [hw,hm] with n hn he
  intro u
  let W := univ.filter (fun i : Fin (n+2) => ∃ q : Fin 3, |u (.inl (i,q))|≤a)
  let B := (large u M).biUnion ends
  have hc : (B.card:ℝ)≤(η/2)*(n+2:ℕ) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hM)).mp
    have hh := (large_site_count u hM.le).trans (mul_le_mul_of_nonneg_left he.2 zero_le_two)
    calc
      _ ≤ 2*(b*(n+2:ℕ)) := hh
      _ = (4*b)*(n+2:ℕ)/2 := by ring
      _ = _ := by rw [←hscale]; ring
  refine ⟨(W∪B)ᶜ,?_,?_⟩
  · rw [compl_compl]
    have hh : ((W∪B).card:ℝ)≤(W.card:ℝ)+(B.card:ℝ) := by exact_mod_cast card_union_le W B
    change (W.card:ℝ)≤(η/2)*(n+2:ℕ) at hn
    linarith only [hh,hn,hc]
  · intro i hi
    have hw : i∉W := fun h => mem_compl.mp hi (mem_union_left _ h)
    have hb : i∉B := fun h => mem_compl.mp hi (mem_union_right _ h)
    refine ⟨(lt_of_not_ge fun h => hw (mem_filter.mpr ⟨mem_univ _,2,h⟩)).le,?_⟩
    intro l hl
    apply le_of_not_gt
    intro h
    exact hb (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,mem_ends i l (mem_filter.mp hl).2⟩)

#print axioms gaussian_good_sites
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
