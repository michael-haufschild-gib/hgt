import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.FixedTenth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ContactRecurrence.IntegerOrbit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrefixDeadlines.HaarWindows.ScalarTicks

/-! # Fixed-error near-peak hits in every sufficiently long block of pair turns -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation
open private continuous_packet from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.PairClosure
open private pair_turn from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.FixedTenth

/-- A strict miss is open in phase space. Translating the compact orbit
of any integer clock back into this open set takes boundedly many turns. -/
private theorem hard_blocks {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε t τ : ℝ)
    (ht : ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t)) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ j∈Finset.Icc n (n+B),
      ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val (t+(j:ℝ)*τ)) := by
  let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
  let V := H.2.isHermitian.eigenvectorUnitary
  let f : ℤ →+ UnitAddTorus (Fin K→Bool) :=
    { toFun := fun n => flow w ((n:ℝ)*τ)
      map_zero' := by funext k; simp [flow]
      map_add' := by intro a b; funext k; simp [flow,add_mul] }
  let A := {z : UnitAddTorus (Fin K→Bool) | ¬HasProjectiveCircuitApproximation K ε s (packet V (flow w t+z))}
  have hadd : Continuous (fun z : UnitAddTorus (Fin K→Bool) => flow w t+z) :=
    continuous_const_add (flow w t)
  have ho : IsOpen A := by
    dsimp only [A]
    simp only [hasProjectiveCircuitApproximation_iff_infDist,not_le]
    exact isOpen_lt continuous_const ((Metric.continuous_infDist_pt _).comp
      ((continuous_packet V).comp hadd))
  have hA : f 0∈A := by
    change ¬HasProjectiveCircuitApproximation K ε s (packet V (flow w t+f 0))
    rwa [map_zero,add_zero,packet_flow]
  obtain ⟨B,hB⟩ := AdaptiveSampling.ContactRecurrence.orbit_neighbourhood f 0 (ho.mem_nhds hA)
  refine ⟨B,fun n => ?_⟩
  obtain ⟨z,⟨hz,hz'⟩,hh⟩ := hB n
  have hpos : 0≤z := (Int.natCast_nonneg n).trans hz
  let j := z.toNat
  have hcast : (j:ℤ)=z := Int.toNat_of_nonneg hpos
  have hc : (j:ℝ)=(z:ℝ) := by exact_mod_cast hcast
  refine ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  change ¬HasProjectiveCircuitApproximation K ε s (packet V (flow w t+f z)) at hh
  have hsplit : flow w (t+(j:ℝ)*τ)=flow w t+f z := by
    funext k
    simp [f,flow,add_mul,hc]
  rwa [←hsplit,packet_flow] at hh

/-- Disjoint blocks turn a uniform waiting bound into an explicit
lower count in every finite interval of indices. -/
private theorem count_blocks (test : ℕ→Prop) (B : ℕ) (h : ∀ n, ∃ j∈Finset.Icc n (n+B), test j)
    (n N : ℕ) :
    N/(B+1) ≤ ((Finset.range N).filter (fun j => test (n+j))).card := by
  choose f hf hgood using h
  let A := Finset.range (N/(B+1))
  let g (l : ℕ) := f (n+l*(B+1))-n
  have hbounds (l : ℕ) : n+l*(B+1) ≤ f (n+l*(B+1)) ∧ f (n+l*(B+1)) < n+(l+1)*(B+1) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hf (n+l*(B+1)))
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hinj : Function.Injective g := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro l
    have a := hbounds l
    have b := hbounds (l+1)
    dsimp only [g]
    omega
  have hsub : A.image g ⊆ (Finset.range N).filter (fun j => test (n+j)) := by
    rintro _ hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    have hb := hbounds l
    have hp := (Nat.le_div_iff_mul_le (by positivity : 0<B+1)).mp
      (Nat.succ_le_of_lt (Finset.mem_range.mp hl))
    change (l+1)*(B+1) ≤ N at hp
    have hl' : n ≤ f (n+l*(B+1)) := (Nat.le_add_right _ _).trans hb.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [g]; omega),?_⟩
    rw [show n+g l=f (n+l*(B+1)) by dsimp only [g]; omega]
    exact hgood _
  simpa only [Finset.card_image_of_injective _ hinj,A,Finset.card_range] using Finset.card_le_card hsub

/-- Starting at a hard observation, the clearance controls the number of
hard observations in every prefix at every sampling period. -/
theorem clearance_tick_count {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε t : ℝ)
    {δ : ℝ} (hδ : δ∈Ioo (0:ℝ) 2) (hgap : ε+δ < orbitCircuitDistance H s t) (τ : ℝ) (N : ℕ) :
    (N:ℝ)*zeroGateArcDensity (2^K) (physicalArc δ/2) ≤
      (((Finset.range N).filter (fun l : ℕ => ¬HasProjectiveCircuitApproximation K ε s
        (unitaryEvolution H.val (t+(l:ℝ)*τ)))).card:ℝ) := by
  apply (ReturnExcursions.PrefixDeadlines.HaarWindows.scalar_tick_floor H hδ (-τ) N).trans
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro l hl
  obtain ⟨hlt,ha⟩ := Finset.mem_filter.mp hl
  refine Finset.mem_filter.mpr ⟨hlt,?_⟩
  intro hf
  change HasProjectiveCircuitApproximation K δ 0 (unitaryEvolution H.val ((l:ℝ)* -τ)) at ha
  have hfit := affordable_add_time H hf ha
  rw [show t+(l:ℝ)*τ+(l:ℝ)* -τ=t by ring,Nat.add_zero] at hfit
  exact hgap.not_ge ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit)

/-- Every specified pair has a positive, prefix-dependent lower fraction
of turns witnessing the stated proportion of the unchanged-error maximum.
The floor applies to every finite block of the record. -/
theorem gaussian_fixed_tenth_collision_blocks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      ∃ m : ℕ, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ s : ℕ, (s ≤ 2^K/(7*(K+1)) ∨ 35*2^K+s < m ∨ (245*(K+1)+1)*(s+1) < m) →
          ∀ (i j : Fin K→Bool), i≠j → ∀ a : ℝ,
            let τ := 1/|w i-w j|
            ∃ t, max 0 a < t ∧ (∀ l : ℕ, flow w (t+(l:ℝ)*τ) i=flow w (t+(l:ℝ)*τ) j) ∧
              (∃ δ∈Ioo (0:ℝ) 2, ∀ N : ℕ, (N:ℝ)*zeroGateArcDensity (2^K) (physicalArc δ/2) ≤
                (((Finset.range N).filter (fun l : ℕ => ¬HasProjectiveCircuitApproximation K (1/10) s
                  (unitaryEvolution H.val (t+(l:ℝ)*τ)))).card:ℝ)) ∧
              ∃ B : ℕ, ∀ n N : ℕ, N/(B+1) ≤ ((Finset.range N).filter (fun l : ℕ =>
                ¬HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val (t+((n+l:ℕ):ℝ)*τ)))).card := by
  filter_upwards [gaussian_every_pair_fixed_tenth_peak,gaussian_path_all_prefixes_maximally_projective] with ω hpeak hspec
  filter_upwards [hpeak] with k hk
  intro K H w
  obtain ⟨m,hm,hh⟩ := hk
  refine ⟨m,hm,?_⟩
  intro s hs i j hij a τ
  obtain ⟨t,ht,he,hf⟩ := hh s a hs i j hij
  have hw : w i≠w j := by
    intro h
    exact (hspec k).injective.ne hij (neg_inj.mp ((div_left_inj' (by positivity : 2*Real.pi≠0)).mp h))
  obtain ⟨B,hB⟩ := hard_blocks H s (1/10) t τ hf
  have hd : 1/10 < orbitCircuitDistance H s t :=
    lt_of_not_ge (fun h => hf ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr h))
  let δ := min 1 ((orbitCircuitDistance H s t-1/10)/2)
  have hδ : δ∈Ioo (0:ℝ) 2 :=
    ⟨lt_min zero_lt_one (half_pos (sub_pos.mpr hd)),(min_le_left ..).trans_lt (by norm_num)⟩
  have hgap : 1/10+δ < orbitCircuitDistance H s t := by
    linarith only [show δ ≤ (orbitCircuitDistance H s t-1/10)/2 from min_le_right ..,hd]
  refine ⟨t,ht,?_,⟨δ,hδ,fun N => clearance_tick_count H s _ t hδ hgap τ N⟩,
    B,?_⟩
  · intro l
    have hturn := pair_turn w i j hw 0 l
    simp only [Nat.cast_zero,zero_mul,zero_add] at hturn
    have hsplit : flow w (t+(l:ℝ)*τ)=flow w t+flow w ((l:ℝ)*τ) := by funext m; simp [flow,add_mul]
    rw [hsplit]
    exact congrArg₂ (·+·) he hturn
  · intro n N
    convert count_blocks _ B hB n N using 1
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter]

#print axioms gaussian_fixed_tenth_collision_blocks
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
