import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.GaussianLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.PlateauLaw

/-! # Counting all positive pair coincidences in physical near-maximum intervals -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation ReturnExcursions.OriginalWait.PrecisionResponse
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive physical coincidences in the half-open observation interval. -/
def collisionWindow (E : I→ℝ) (a b : ℝ) : Finset ℝ :=
  let w := fun i => E i/(2*Real.pi)
  collisionDates w b \ collisionDates w a

def risingPairs (E : I→ℝ) : Finset (I×I) :=
  Finset.univ.filter (fun p : I×I => E p.2<E p.1)

private theorem mem_window (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {a b t : ℝ}
    (ha : 0≤a) (hab : a≤b) :
    t∈collisionWindow E a b ↔ a<t ∧ t≤b ∧ ¬Function.Injective (flow (fun i => E i/(2*Real.pi)) t) := by
  let w := fun i => E i/(2*Real.pi)
  have hw : Function.Injective w := fun i j h => hi.injective ((div_left_inj' (by positivity : 2*Real.pi≠0)).mp h)
  rw [collisionWindow,Finset.mem_sdiff,mem_collisionDates w hw (ha.trans hab),mem_collisionDates w hw ha]
  constructor
  · rintro ⟨⟨ht,hle,hn⟩,h⟩
    exact ⟨lt_of_not_ge (fun hta => h ⟨ht,hta,hn⟩),hle,hn⟩
  · rintro ⟨hta,hle,hn⟩
    exact ⟨⟨ha.trans_lt hta,hle,hn⟩,fun h => hta.not_ge h.2.1⟩

private theorem beat_card (g T : ℝ) : (beatDates g T).card=⌊T*max 0 g⌋₊ := by
  by_cases hg : 0<g
  · have hinj : Function.Injective (fun m : ℕ => (m:ℝ)/g) := by
      intro i j h
      exact_mod_cast (div_left_inj' hg.ne').mp h
    rw [beatDates,Finset.card_image_of_injective _ hinj]
    simp
  · simp [beatDates,max_eq_left (le_of_not_gt hg)]

private theorem cumulative_error (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {T : ℝ} (hT : 0≤T) :
    let w := fun i => E i/(2*Real.pi)
    T*pairTurnRate E-((collisionDates w T).card:ℝ) ∈ Icc (0:ℝ) ((risingPairs E).card:ℝ) := by
  intro w
  let g (p : I×I) := max 0 (E p.1-E p.2)/(2*Real.pi)
  have hc : (collisionDates w T).card=∑ p : I×I, ⌊T*g p⌋₊ := by
    simpa [w,g,beat_card,←sub_div,←max_div_div_right (by positivity : 0≤2*Real.pi)] using
      counted_once E hi hT (fun _=>True)
  rw [hc,Nat.cast_sum]
  change T*(∑ p, g p)-(∑ p, (⌊T*g p⌋₊:ℝ))∈_
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun p _ => sub_nonneg.mpr (Nat.floor_le (mul_nonneg hT
    (div_nonneg (le_max_left ..) (by positivity))))),?_⟩
  have he (p : I×I) : T*g p-(⌊T*g p⌋₊:ℝ) ≤ if E p.2<E p.1 then 1 else 0 := by
    split_ifs with hp
    · linarith only [Nat.lt_floor_add_one (T*g p)]
    · simp [g,max_eq_left (sub_nonpos.mpr (le_of_not_gt hp))]
  simpa only [Finset.sum_boole,risingPairs]
    using Finset.sum_le_sum (s:=Finset.univ) (fun p _=>he p)

/-- Endpoints each lose less than one turn per rising pair. Subtraction
keeps the discrepancy within that same count on every translated interval. -/
theorem collision_discrepancy (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) :
    |((collisionWindow E a b).card:ℝ)-(b-a)*pairTurnRate E| ≤ (risingPairs E).card := by
  let w := fun i => E i/(2*Real.pi)
  have hw : Function.Injective w := fun i j h => hi.injective ((div_left_inj' (by positivity : 2*Real.pi≠0)).mp h)
  have hsub : collisionDates w a⊆collisionDates w b := by
    intro t ht
    obtain ⟨hp,hl,hn⟩ := (mem_collisionDates w hw ha).mp ht
    exact (mem_collisionDates w hw (ha.trans hab)).mpr ⟨hp,hl.trans hab,hn⟩
  have h₁ := cumulative_error E hi ha
  have h₂ := cumulative_error E hi (ha.trans hab)
  change a*pairTurnRate E-((collisionDates w a).card:ℝ)∈Icc (0:ℝ) _ at h₁
  change b*pairTurnRate E-((collisionDates w b).card:ℝ)∈Icc (0:ℝ) _ at h₂
  rw [collisionWindow,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),sub_mul]
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₂.1,h₁.2]⟩

/-- At every observation origin a recurrent near-maximum interval contains
the full collision flux for its duration, with at most one turn of
discrepancy per rising pair. Every observed collision is hard at one tenth. -/
theorem gaussian_near_peak_collision_windows :
    ∃ C : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ γ α : ℝ, 0≤γ → γ<α → α<1 → ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun j => -H.2.isHermitian.eigenvalues j
      let b := ⌊(((α-γ)/12)^2)*(K:ℝ)^2⌋₊
      let R := (2:ℝ)^(γ*(K:ℝ))
      let L := ⌊(2:ℝ)^(α*(K:ℝ))⌋₊
      let G := (2:ℝ)^(D^C)
      ∃ m>D/(7*(K+1)), IsRecurrentOrbitCircuitMaximumAt H (1/10+2/(2:ℝ)^b) m ∧
        ∀ a≥(0:ℝ), ∃ z∈Icc (a+R) (a+R+G), let S := collisionWindow E (z-R) (z+R)
          |(S.card:ℝ)-2*R*pairTurnRate E| ≤ (risingPairs E).card ∧
          ∀ s : ℕ, s + L < m →
            (∀ t∈S, ¬HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t)) ∧
              2*R*pairTurnRate E-(risingPairs E).card ≤
                (((collisionWindow E a (a+2*R+G)).filter (fun t =>
                  ¬HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t))).card:ℝ) := by
  obtain ⟨C,h⟩ := AccuracyScales.TenthPlateau.gaussian_tenth_error_quadratic_precision_intervals
  refine ⟨C,?_⟩
  filter_upwards [h,gaussian_path_all_prefixes_maximally_projective] with ω hh hspec
  intro γ α hγ hγα hα
  filter_upwards [hh γ α hγ hγα hα] with k hk
  intro K D H E b R L G
  obtain ⟨m,hm,hmax,hw⟩ := hk
  refine ⟨m,hm,hmax,?_⟩
  intro a ha
  obtain ⟨z,hz,hhard⟩ := hw (a+R)
  refine ⟨z,hz,?_⟩
  intro S
  have hi : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_neg (hspec k)
  have hR : 0≤R := Real.rpow_nonneg (by norm_num) _
  have hl : 0≤z-R := by linarith only [hz.1,ha]
  have hab : z-R≤z+R := by linarith only [hR]
  have hcount : |(S.card:ℝ)-2*R*pairTurnRate E| ≤ (risingPairs E).card := by
    simpa only [show z+R-(z-R)=2*R by ring] using collision_discrepancy E hi hl hab
  refine ⟨hcount,?_⟩
  intro s hs
  have hh (t) (ht : t∈S) : ¬HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t) := by
    obtain ⟨hlo,hup,_⟩ := (mem_window E hi hl hab).mp ht
    have hs' := hhard (t-z) (abs_le.mpr ⟨by linarith only [hlo],by linarith only [hup]⟩) s
    rw [show z+(t-z)=t by ring] at hs'
    exact fun hf => hs.not_ge (hs' hf)
  refine ⟨hh,(show 2*R*pairTurnRate E-(risingPairs E).card ≤ (S.card:ℝ) by
    linarith only [(abs_le.mp hcount).1]).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro t ht
  obtain ⟨hlo,hup,hcol⟩ := (mem_window E hi hl hab).mp ht
  have hG : 0≤G := by dsimp only [G]; positivity
  have hz' : z≤a+R+G := hz.2
  exact Finset.mem_filter.mpr ⟨(mem_window E hi ha (by linarith only [hR,hG])).mpr
    ⟨by linarith only [hz.1,hlo],by linarith only [hz',hup],hcol⟩,hh t ht⟩

#print axioms collision_discrepancy
#print axioms gaussian_near_peak_collision_windows
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
