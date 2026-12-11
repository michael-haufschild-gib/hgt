import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.EntrySigns
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.TranslatedSigns

/-! # Simultaneous shifted midpoint hardness at genuine scalar entries

The winding classes form a finite alphabet. Their limiting frequencies control
every subset at once, including the affordable signs of any finite shift grid.
-/

open Matrix Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation
open private complement_bound from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.ConditionalMidpoints
noncomputable section

/-- Share of records admitting a cheap circuit at some shifted physical midpoint. -/
def cheapShiftGridFraction {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε : ℝ)
    (G F : Finset ℝ) : ℝ :=
  ((F.filter (fun t => ∃ b ∈ G, HasProjectiveCircuitApproximation K ε s
    (unitaryEvolution H.val (t/2+b)))).card:ℝ)/F.card

private theorem shadow_grid_bound {K d : ℕ} (hK : 64≤K) (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K → Bool) ℂ)
    (F : ℝ → Finset ℝ)
    (family : ∀ x : Fin d → Bool, ∃ A : ℝ → Finset ℝ, (∀ T, A T ⊆ F T) ∧
      (∀ T, ∀ t ∈ A T, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
        z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5) ∧
      Tendsto (fun T : ℝ => ((A T).card:ℝ)/((F T).card:ℝ)) atTop (𝓝 (1/(2:ℝ)^d)))
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop, ∀ (G : Finset ℝ) (ε : ℝ), ε≤6/25 →
      cheapShiftGridFraction H (nearHilbertContinuousCircuitBudget K) ε G (F T) <
        (G.card:ℝ)/(2:ℝ)^(31*(2^K/64))+δ := by
  classical
  choose A hA hs hl using family
  let O (Y : Finset (Fin d → Bool)) (T : ℝ) := F T \ Y.biUnion (fun x => A x T)
  have hall (Y : Finset (Fin d → Bool)) : ∀ᶠ T : ℝ in atTop, ((O Y T).card:ℝ)/(F T).card <
      1-Y.card*(1/(2:ℝ)^d)+δ := by
    apply complement_bound Y F (O Y) A _ δ hδ (fun _ => Finset.sdiff_subset) (fun x _ => hA x)
    · intro x hx T
      apply Finset.disjoint_left.mpr
      intro t ht hc
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_biUnion.mpr ⟨x,hx,ht⟩)
    · intro T x _ y _ hne
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨z,hz,hd⟩ := hs x T t ht
      obtain ⟨w,hw,hd'⟩ := hs y T t ht'
      exact hne (same_sign_of_common_midpoint e V _ x y z w hz hw hd hd')
    · exact fun x _ => hl x
  filter_upwards [Filter.eventually_all.mpr hall] with T hT G ε hε
  let P := nearHilbertContinuousCircuitBudget K
  let a := 31*(2^K/64)
  let W (b : ℝ) : unitaryGroup (Fin K → Bool) ℂ :=
    ⟨unitaryEvolution H.val b,unitaryEvolution_mem_unitary H.2 b⟩
  let B := G.biUnion fun b => translatedAffordableSigns e V (W b) P
  let Y := Bᶜ
  let C := (F T).filter fun t => ∃ b ∈ G, HasProjectiveCircuitApproximation K ε P
    (unitaryEvolution H.val (t/2+b))
  have hsub : C ⊆ O Y T := by
    intro t ht
    obtain ⟨hf,b,hb,hfit⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_sdiff.mpr ⟨hf,?_⟩
    intro hm
    obtain ⟨x,hx,htx⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨z,hz,hd⟩ := hs x T t htx
    let R := anchoredSpectralBooleanReflection e V x
    have hr : ProjectiveCircuitSeparated K (11/25) P ((W b).val*R) := by
      by_contra h
      exact (Finset.mem_compl.mp hx) (Finset.mem_biUnion.mpr
        ⟨b,hb,(mem_translatedAffordableSigns e V (W b) x).mpr h⟩)
    have hu : (W b).val*unitaryEvolution H.val (t/2)=unitaryEvolution H.val (t/2+b) := by
      rw [add_comm (t/2) b]
      simpa only [W,add_sub_cancel_right] using unitaryEvolution_sub_mul H (b+t/2) (t/2)
    have hd' : ‖unitaryEvolution H.val (t/2+b)-z • ((W b).val*R)‖≤1/5 := by
      rw [←hu,←Matrix.mul_smul,←mul_sub,CStarRing.norm_coe_unitary_mul]
      exact hd
    exact hard_of_sign_shadow _ _ hz hd' hr ε hε hfit
  have ht : Fintype.card (Fin d → Bool)=2^d := by simp
  have hsize : B.card+Y.card=2^d := by
    dsimp only [Y]; rw [Finset.card_compl]
    have hle := Finset.card_le_univ B
    omega
  have hreal : (B.card:ℝ)+(Y.card:ℝ)=(2:ℝ)^d := by exact_mod_cast hsize
  have heq : 1-(Y.card:ℝ)*(1/(2:ℝ)^d)=(B.card:ℝ)/(2:ℝ)^d := by
    field_simp
    linarith only [hreal]
  have hprice : (2:ℝ)^a*(B.card:ℝ)≤(G.card:ℝ)*(2:ℝ)^d := by
    exact_mod_cast nearHilbert_translated_grid_fraction hK e V G W
  have hmass : (B.card:ℝ)/(2:ℝ)^d ≤ (G.card:ℝ)/(2:ℝ)^a := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (B.card:ℝ)]
    exact hprice
  have hbound := hT Y
  rw [heq] at hbound
  change (C.card:ℝ)/(F T).card < _
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Nat.cast_nonneg (F T).card)).trans_lt (hbound.trans_le (add_le_add hmass le_rfl))

/-- For each closing label, every finite shift grid obeys the same counting
bound beyond one horizon depending only on the prefix, label and slack. -/
theorem gaussian_pair_shift_grid :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let r := physicalArc (1/10)
      64≤K → ∀ i j, E j<E i → ∀ δ > (0:ℝ),
        ∀ᶠ T : ℝ in atTop, ∀ (G : Finset ℝ) (ε : ℝ), ε≤6/25 →
          cheapShiftGridFraction H (nearHilbertContinuousCircuitBudget K) ε G
            (markedDates E i j r (forwardUnitArc r) T) < (G.card:ℝ)/(2:ℝ)^(31*(2^K/64))+δ := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K u H E r hK i j hg δ hδ
  let d := 2^K-1
  have hdim : 2^K=d+1 := by have h := Nat.two_pow_pos K; dsimp only [d]; omega
  let e := (qubitConfigFin K).trans (finCongr hdim)
  exact shadow_grid_bound hK H e _ _ (sign_entry_family H (hspec k) e i j hg) hδ

/-- Count every genuine positive scalar entry once. Its midpoint is cheap
somewhere on a prescribed shift grid with upper fraction at most
grid cardinality times 2^(-31D/64), uniformly even for horizon-dependent grids. -/
theorem gaussian_entry_shift_grid :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let r := physicalArc (1/10)
      64≤K → ∀ δ > (0:ℝ),
        ∀ᶠ T : ℝ in atTop, ∀ (G : Finset ℝ) (ε : ℝ), ε≤6/25 →
          cheapShiftGridFraction H (nearHilbertContinuousCircuitBudget K) ε G (entryDates E r T) <
            (G.card:ℝ)/(2:ℝ)^(31*(2^K/64))+δ := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K u H E r hK δ hδ
  let d := 2^K-1
  have hdim : 2^K=d+1 := by have h := Nat.two_pow_pos K; dsimp only [d]; omega
  let e := (qubitConfigFin K).trans (finCongr hdim)
  exact shadow_grid_bound hK H e _ _ (fun x => all_entry_sign_family H (hspec k) e x) hδ

#print axioms gaussian_pair_shift_grid
#print axioms gaussian_entry_shift_grid
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
