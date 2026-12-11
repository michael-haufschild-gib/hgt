import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignCount

/-! # Conditional midpoint complexity at ordered scalar entrances -/

open Matrix Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation
noncomputable section

/-- Fraction of recorded entry dates whose physical midpoint fits the given budget. -/
def cheapMidpointFraction {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε : ℝ)
    (F : Finset ℝ) : ℝ :=
  ((F.filter (fun t => HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val (t/2)))).card:ℝ)/F.card

/-- A disjoint family of certified hard classes leaves only the complementary
mass for cheap records. Zero denominators do not affect the inequality. -/
private theorem complement_bound {X : Type*} [DecidableEq X] (hard : Finset X)
    (F C : ℝ → Finset ℝ) (A : X → ℝ → Finset ℝ) (v δ : ℝ) (hδ : 0<δ)
    (hCF : ∀ T, C T ⊆ F T) (hAF : ∀ x ∈ hard, ∀ T, A x T ⊆ F T)
    (hAC : ∀ x ∈ hard, ∀ T, Disjoint (A x T) (C T))
    (hAA : ∀ T, (↑hard : Set X).PairwiseDisjoint (fun x => A x T))
    (hl : ∀ x ∈ hard, Tendsto (fun T : ℝ => ((A x T).card:ℝ)/(F T).card) atTop (𝓝 v)) :
    ∀ᶠ T : ℝ in atTop, ((C T).card:ℝ)/(F T).card < 1-hard.card*v+δ := by
  classical
  let w (T : ℝ) := ∑ x ∈ hard, ((A x T).card:ℝ)/(F T).card
  have hw : Tendsto w atTop (𝓝 ((hard.card:ℝ)*v)) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using tendsto_finsetSum hard hl
  filter_upwards [hw.eventually_const_lt (show (hard.card:ℝ)*v-δ<hard.card*v by linarith only [hδ])] with T hT
  let B := hard.biUnion (fun x => A x T)
  have hB : B ⊆ F T := by
    intro t ht
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp ht
    exact hAF x hx T h
  have hd : Disjoint B (C T) := by
    apply Finset.disjoint_left.mpr
    intro t ht hc
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp ht
    exact Finset.disjoint_left.mp (hAC x hx T) h hc
  have hcard := Finset.card_le_card (Finset.union_subset hB (hCF T))
  rw [Finset.card_union_of_disjoint hd] at hcard
  have hwT : w T=(B.card:ℝ)/(F T).card := by
    dsimp only [w,B]
    rw [Finset.card_biUnion (hAA T),Nat.cast_sum,Finset.sum_div]
  have hsum : w T+((C T).card:ℝ)/(F T).card ≤ 1 := by
    rw [hwT,←add_div]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)).trans
      (div_self_le_one _)
  linarith only [hsum,hT]

/-- Every insufficiently expensive midpoint must avoid the uniformly
distributed winding classes of all hard anchored signs. -/
theorem conditional_midpoint_sign_bound {K d : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (i j : Fin K → Bool)
    (hg : -H.2.isHermitian.eigenvalues j < -H.2.isHermitian.eigenvalues i)
    (s : ℕ) {ε δ : ℝ} (he : ε≤6/25) (hδ : 0<δ) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let V := H.2.isHermitian.eigenvectorUnitary
    let F := markedDates E i j (physicalArc (1/10)) (forwardUnitArc (physicalArc (1/10)))
    ∀ᶠ T : ℝ in atTop, cheapMidpointFraction H s ε (F T) <
      (affordableSigns e V s).card/(2:ℝ)^d+δ := by
  classical
  intro E V F
  let C (T : ℝ) := (F T).filter fun t => HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val (t/2))
  let B := affordableSigns e V s
  let hard := Bᶜ
  choose A hA hshadow hlim using sign_entry_family H hi e i j hg
  have hAC (x) (hx : x ∈ hard) (T : ℝ) : Disjoint (A x T) (C T) := by
    apply Finset.disjoint_left.mpr
    intro t ht hc
    obtain ⟨z,hz,hz'⟩ := hshadow x T t ht
    have hhard : ProjectiveCircuitSeparated K (11/25) s (anchoredSpectralBooleanReflection e V x) := by
      by_contra h
      exact (Finset.mem_compl.mp hx) ((mem_affordableSigns ..).mpr h)
    exact hard_of_sign_shadow _ _ hz hz' hhard _ he (Finset.mem_filter.mp hc).2
  have hAA (T : ℝ) : (↑hard : Set (Fin d → Bool)).PairwiseDisjoint (fun x => A x T) := by
    intro x _ y _ hne
    apply Finset.disjoint_left.mpr
    intro t hx hy
    obtain ⟨z,hz,hd⟩ := hshadow x T t hx
    obtain ⟨w,hw,hd'⟩ := hshadow y T t hy
    exact hne (same_sign_of_common_midpoint e V _ x y z w hz hw hd hd')
  have h := complement_bound hard F C A (1/(2:ℝ)^d) δ hδ
    (fun T => Finset.filter_subset ..) (fun x _ T => hA x T) hAC hAA (fun x _ => hlim x)
  have ht : Fintype.card (Fin d → Bool)=2^d := by simp
  have hsize : B.card+hard.card=2^d := by
    dsimp only [hard]
    rw [Finset.card_compl]
    have hle := Finset.card_le_univ B
    omega
  have hreal : (B.card:ℝ)+(hard.card:ℝ)=(2:ℝ)^d := by exact_mod_cast hsize
  have heq : 1-(hard.card:ℝ)*(1/(2:ℝ)^d)=(B.card:ℝ)/(2:ℝ)^d := by
    field_simp
    linarith only [hreal]
  rwa [heq] at h

/-- On every sufficiently long frozen Gaussian prefix, through every
ordered closing pair, the upper limiting fraction of scalar entries whose
half-time evolution fits the near-Hilbert budget is at most 2^(-31D/64).
The bound holds at every midpoint tolerance up to 6/25. -/
theorem gaussian_conditional_midpoint_hardness :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      64≤K → ∀ i j, E j<E i → ∀ ε : ℝ, ε≤6/25 → ∀ δ > (0:ℝ),
        let F := markedDates E i j (physicalArc (1/10)) (forwardUnitArc (physicalArc (1/10)))
        ∀ᶠ T : ℝ in atTop, cheapMidpointFraction H (nearHilbertContinuousCircuitBudget K) ε (F T) <
          1/(2:ℝ)^(31*(2^K/64))+δ := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K u H E hK i j hg ε he δ hδ F
  let d := 2^K-1
  have hdim : 2^K=d+1 := by
    have hpos := Nat.two_pow_pos K
    dsimp only [d]
    omega
  let e := (qubitConfigFin K).trans (finCongr hdim)
  let V := H.2.isHermitian.eigenvectorUnitary
  let P := nearHilbertContinuousCircuitBudget K
  let b := 31*(2^K/64)
  have hcount : (2:ℝ)^b*((affordableSigns e V P).card:ℝ) ≤ (2:ℝ)^d := by
    exact_mod_cast nearHilbert_affordableSigns_fraction hK e V
  have hmass : ((affordableSigns e V P).card:ℝ)/(2:ℝ)^d ≤ 1/(2:ℝ)^b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact hcount
  filter_upwards [conditional_midpoint_sign_bound H (hspec k) e i j hg P he hδ] with T hT
  exact hT.trans_le (add_le_add hmass le_rfl)

/-- Summing the closing-pair bounds counts tied labels with multiplicity.
Their combined rate equals the rate of genuine entries counted once. -/
theorem gaussian_scalar_entry_midpoint_hardness :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let r := physicalArc (1/10)
      64≤K → ∀ ε : ℝ, ε≤6/25 → ∀ δ > (0:ℝ),
        ∀ᶠ T : ℝ in atTop, cheapMidpointFraction H (nearHilbertContinuousCircuitBudget K) ε (entryDates E r T) <
          1/(2:ℝ)^(31*(2^K/64))+δ := by
  classical
  filter_upwards [gaussian_conditional_midpoint_hardness,gaussian_path_all_prefixes_maximally_projective,
    gaussian_empty_visit_flux] with ω hpair hspec hflux k
  intro K u H E r hK ε he δ hδ
  let I := Fin K → Bool
  let F (p : I×I) := markedDates E p.1 p.2 r (forwardUnitArc r)
  let pos (t : ℝ) := HasProjectiveCircuitApproximation K ε (nearHilbertContinuousCircuitBudget K) (unitaryEvolution H.val (t/2))
  let C (S : Finset ℝ) := S.filter pos
  let b := 1/(2:ℝ)^(31*(2^K/64))
  let α := b+δ/2
  have hα : 0<α := by dsimp only [α,b]; positivity
  have hε0 : 0 < (1/10:ℝ) := by norm_num
  have hεsmall : (1/10:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr : r∈Ioo (0:ℝ) (1/2) := (physicalArc_spec hε0 hεsmall).1
  let rate := r^(2^K-2)*pairTurnRate E
  obtain ⟨_,hpos,hw,_⟩ := hflux k (1/10) hε0 hεsmall
  have hrate : 0<rate := hpos
  have htotal : Tendsto (fun T : ℝ => ((entryDates E r T).card:ℝ)/T) atTop (𝓝 rate) := hw
  have hdim : Fintype.card I=2^K := by simp [I]
  let M (T : ℝ) := ∑ p : I×I, ((F p T).card:ℝ)
  have hM : Tendsto (fun T : ℝ => M T/T) atTop (𝓝 rate) := by
    unfold M rate
    rw [←hdim,pairTurnRate,Finset.mul_sum]
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum _ fun p _ => markedDates_rate E (maximallyProjectiveEnergy_neg (hspec k))
      p.1 p.2 ⟨r,hr.1.le,hr.2.le⟩ (forwardUnitArc r) (Or.inr rfl)
  have hratio : Tendsto (fun T : ℝ => M T/(entryDates E r T).card) atTop (𝓝 1) := by
    have h := hM.div htotal hrate.ne'
    rw [div_self hrate.ne'] at h
    exact h.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT; exact div_div_div_cancel_right₀ hT.ne' _ _)
  have hlim := hratio.const_mul α
  rw [mul_one] at hlim
  have hp (p : I×I) : ∀ᶠ T : ℝ in atTop, ((C (F p T)).card:ℝ) ≤ α*((F p T).card:ℝ) := by
    by_cases hij : E p.2<E p.1
    · filter_upwards [hpair k hK p.1 p.2 hij ε he (δ/2) (half_pos hδ)] with T h
      by_cases hz : (F p T).card=0
      · have hempty := Finset.card_eq_zero.mp hz
        simp [hempty,C]
      · exact ((div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mp h).le
    · filter_upwards [] with T
      simp [F,markedDates,if_neg hij,C]
  filter_upwards [Filter.eventually_all.mpr hp,hlim.eventually_lt_const (show α<b+δ by dsimp only [α]; linarith only [hδ])]
    with T hcount hupper
  have hsub : C (entryDates E r T) ⊆ Finset.univ.biUnion (fun p : I×I => C (F p T)) := by
    intro t ht
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hc⟩⟩
  have hc : ((C (entryDates E r T)).card:ℝ) ≤ ∑ p : I×I, ((C (F p T)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hbudget : ((C (entryDates E r T)).card:ℝ) ≤ α*M T := hc.trans <|
    (Finset.sum_le_sum fun p _ => hcount p).trans_eq (Finset.mul_sum ..).symm
  change ((C (entryDates E r T)).card:ℝ)/(entryDates E r T).card < b+δ
  exact (div_le_div_of_nonneg_right hbudget (Nat.cast_nonneg _)).trans_lt
    (by simpa only [mul_div_assoc] using hupper)

#print axioms gaussian_conditional_midpoint_hardness
#print axioms gaussian_scalar_entry_midpoint_hardness
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
