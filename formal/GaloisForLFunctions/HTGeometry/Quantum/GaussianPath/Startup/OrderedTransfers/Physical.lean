import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Detection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.PhysicalGateCharge

/-! # Absence of extensive families of missing transfers

The circuit and the missing transfers are arbitrary after observing
the chain. Only the separation and orientation are fixed. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
open PhysicalLength.LocalWindow MeasureTheory Filter
open scoped Classical Topology
variable {m d R : ℕ} {b : Bool} {A T γ c t δ η κ : ℝ}
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
open private residue_spacing from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.SeparatedCuts
open private grid near_grid overlap_change from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.UniformOverlap
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw

def overlapScore (C : TwoQubitCircuit (n+2)) (t : ℝ) (ω : PathPauliDisorder) :=
  ‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t))
    (choiVector C.eval.val)‖

private theorem far {i j : Fin (n+1)} (hij : i ≠ j)
    (he : i.val%(2*R+2)=j.val%(2*R+2)) : Disjoint (zone i R) (zone j R) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hl,hr⟩ := (mem_filter.mp hx).2
  obtain ⟨hl',hr'⟩ := (mem_filter.mp hx').2
  have hi : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hi with h|h
  · have := residue_spacing he h;omega
  have := residue_spacing he.symm h;omega

private theorem group (ω : PathPauliDisorder) (C : TwoQubitCircuit (n+2))
    (hm : 0 < m) (hR : d < R) (hδ : δ < c) (hw : 36*|t| *γ ≤ δ)
    (hi : ∀ v : ℝ, (m:ℝ)*(c-δ)*v ≤ 2*Real.sqrt m+m*δ → v < κ)
    (ho : κ ≤ overlapScore C t ω)
    (G : Finset (Fin (n+1))) (hh : invisible (circuitWord C) d b G)
    (hs : ∀ i ∈ G, usable (readout d b) R γ c t ω i)
    (he : ∀ i ∈ G, ∀ j ∈ G, i.val%(2*R+2)=j.val%(2*R+2)) :
    (G.card:ℝ) ≤ m := by
  by_contra! hbig
  have h : m ≤ Fintype.card ↥G := by rw [Fintype.card_coe];exact_mod_cast hbig.le
  let pick (i : Fin m) : G := (Fintype.equivFin G).symm (Fin.castLE h i)
  let e (i) := (pick i).val
  let u := pathPauliDisorderShell ω n
  have hmem (i) : e i ∈ G := (pick i).property
  have ht (i) := hs _ (hmem i)
  have hbr (i) : ∃ a z : Fin (n+1), a < e i ∧ e i < z ∧ (e i).val ≤ a.val+R ∧
      z.val ≤ (e i).val+R ∧ ‖edgePart u a‖ ≤ 9*γ ∧ ‖edgePart u z‖ ≤ 9*γ := by
    have hmiss : e i ∉ missedBonds n R γ ω := fun hh => (ht i).2.2.1 (mem_filter.mp hh).2
    exact brackets_of_not_missed ω (ht i).1 (ht i).2.1 hmiss
  choose a z ha hz hl hr h₁ h₂ using hbr
  refine ho.not_gt (hi _ (separated (b:=b) hm u t C e a z hR (fun i => (ht i).1)
    (fun i => ⟨ha i,hz i⟩) ?_ ?_ (fun i j => hh _ (hmem i) _ (hmem j))
    hδ (fun i => (ht i).2.2.2) ?_))
  · intro i x hx
    have hx' := mem_Ioc.mp hx
    have hle : (a i).val < x.val ∧ x.val ≤ (z i).val := hx'
    have := hl i
    have := hr i
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · intro i j hij
    refine far ?_ (he _ (hmem i) _ (hmem j))
    intro h'
    have hi' := (Fintype.equivFin G).symm.injective (Subtype.ext h' : pick i=pick j)
    have hv := congrArg Fin.val hi'
    exact hij (Fin.ext hv)
  intro i
  exact (mul_le_mul_of_nonneg_left (add_le_add (h₁ i) (h₂ i))
    (show 0 ≤ 2*|t| by positivity)).trans ((show 2*|t| *(9*γ+9*γ)=36*|t| *γ by ring).le.trans hw)

def obstructed (d : ℕ) (b : Bool) (η κ : ℝ) (n : ℕ) (t : ℝ) : Set PathPauliDisorder :=
  {ω | ∃ (C : TwoQubitCircuit (n+2)) (s : Finset (Fin (n+1))),
    invisible (circuitWord C) d b s ∧ η*(n+1:ℕ) ≤ (s.card:ℝ) ∧ κ ≤ overlapScore C t ω}

theorem fixed_tail (d : ℕ) (b : Bool) (T : ℝ) (ha : 0 < A) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ L > 0, ∃ α > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      pathPauliDisorderLaw.real (obstructed d b η κ n t) ≤ L*Real.exp (-α*n) := by
  let p := η/16
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨c,hc,hgood⟩ := window_tail (X:=readout d b) (r:=d+1) (T:=T) (localized d b)
    (fun {_} e t => measurable_readout d b e t)
    (fun {_} _ _ _ => abs_nonneg _) (by norm_num) ha hp (gaussian_signal d b ha hp)
  obtain ⟨δ,hδ,hδc,m,hm,hi⟩ := overlap_parameters hc hκ
  let γ := δ/(72*(|T|+1))
  have hγ : 0 < γ := div_pos hδ (by positivity)
  have hscale : 72*(|T|+1)*γ=δ := by unfold γ;field_simp
  obtain ⟨R,hR,hbad⟩ := hgood γ hγ (hscale.le.trans hδc.le)
  refine PhysicalLength.LocalWindow.exponential (M:=((2*R+2:ℕ):ℝ)*m)
    ha hp (obstructed d b η κ) hbad ?_
  rintro n t ht ω ⟨C,s,hs,hlarge,ho⟩
  have hw : 36*|t| *γ ≤ δ := by
    rw [←hscale]
    apply mul_le_mul_of_nonneg_right _ hγ.le
    linarith only [ht,abs_nonneg t]
  rw [show 16*p=η by unfold p; ring]
  refine hlarge.trans (colors (by omega : 0 < 2*R+2) _ _ ?_)
  intro G hG he
  have hsub : G ⊆ s := fun _ h => (mem_sdiff.mp (hG h)).1
  exact group ω C hm (by omega : d < R) hδc hw hi ho G
    (fun i h j h' => hs i (hsub h) j (hsub h'))
    (fun _ h => of_not_not fun h' => (mem_sdiff.mp (hG h)).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)) he

/-- Every positive density of triangular missing transfers excludes
fixed overlap with the physical evolution at every compact date. -/
theorem gaussian_missing (d : ℕ) (b : Bool) (T : ℝ) (ha : 0 < A) (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ω ∉ obstructed d b η κ n t := by
  by_cases hT : A ≤ T
  · obtain ⟨C,hC,hbound⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
    obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (T-A) (4*C/κ))
    have hg := PhysicalLength.grid_avoid hT (obstructed d b η (κ/2))
      (fixed_tail d b T ha hη (half_pos hκ))
    filter_upwards [hg,hbound] with ω hω hnorm
    filter_upwards [hω,hnorm,eventually_ge_atTop n₀,eventually_ge_atTop 2] with n hn hH hnn hn₂
    rintro t ht ⟨V,s,hs,hsize,hfit⟩
    have hlarge := hn₀.trans_le (Nat.cast_le.mpr hnn)
    have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨j,hj⟩ := near_grid ht hnpos ((le_max_left ..).trans_lt hlarge)
    let u := grid A T n j.val
    have hb : ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-
        unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) u‖ ≤ κ/2 := by
      apply (norm_unitaryEvolution_time_sub_le (isSelfAdjoint_pathHamiltonian _) t u).trans
      apply (mul_le_mul hH hj (abs_nonneg _) (mul_nonneg hC.le (Nat.cast_nonneg _))).trans
      have hK := (div_lt_iff₀ hκ).mp ((le_max_right ..).trans_lt hlarge)
      have hN : (n:ℝ)+2 ≤ 2*n := by exact_mod_cast (show n+2 ≤ 2*n by omega)
      have h := mul_le_mul_of_nonneg_left hN hC.le
      rw [Nat.cast_add,Nat.cast_ofNat,mul_one_div,div_le_iff₀ (sq_pos_of_pos hnpos)]
      nlinarith only [h,mul_le_mul_of_nonneg_right hK.le hnpos.le]
    apply hn j
    refine ⟨V,s,hs,hsize,?_⟩
    have h : overlapScore V t ω-overlapScore V u ω ≤ κ/2 :=
      (overlap_change _ _ V.eval.val V.eval.property).trans hb
    change κ/2 ≤ overlapScore V u ω
    linarith only [h,hfit]
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ ht => (hT (ht.1.trans ht.2)).elim

#print axioms fixed_tail
#print axioms gaussian_missing

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers

/-! ## Twice the number of wires

Boundedly many offsets suffice for any given deficit from two
gates per site. The first connectivity count charges mergers.
The second charges calls inside existing components. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
open MeasureTheory Filter RepeatedGates.Temporal.Feedback
variable {A T κ η δ : ℝ}

private theorem combine {B D W N G Q U V : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hW : 0 < W) (hN : 0 < N) (hδ : 0 < δ)
    (h₁ : 4 ≤ B*δ) (h₂ : W ≤ D*δ) (h₃ : 2*W ≤ N*δ) (h₄ : 2 ≤ N*δ)
    (hu : U*D ≤ N) (hv : W*V ≤ δ*N)
    (hr : (1-δ)*N+Q < G)
    (hc : B*(N+1) ≤ B*Q+2*G + B*W*(U+2+V)) :
    (2-8*δ)*(N+1) < G := by
  by_contra! h
  have hg : G ≤ (2-7*δ)*N := by linarith only [h,h₄,hδ]
  have hgu : G ≤ 2*N := by linarith only [hg,mul_pos hδ hN]
  have hq : Q < (1-6*δ)*N := by linarith only [hg,hr]
  have hw : W*U ≤ δ*N := by
    apply le_of_mul_le_mul_right _ hD
    linarith only [mul_le_mul_of_nonneg_left hu hW.le,mul_le_mul_of_nonneg_right h₂ hN.le]
  have hcost : W*(U+2+V) ≤ 3*δ*N := by linarith only [hw,h₃,hv]
  linarith only [hc,hB,hN,hgu,mul_lt_mul_of_pos_left hq hB,
    mul_le_mul_of_nonneg_left hcost hB.le,mul_le_mul_of_nonneg_right h₁ hN.le]

theorem repeat_charge {ω : PathPauliDisorder} {t : ℝ} {C : TwoQubitCircuit (n+2)}
    (he : ω ∉ cutOverlapEvent n t δ κ) (ho : κ ≤ overlapScore C t ω) :
    (1-δ)*(n+1:ℕ)+(redundant (circuitWord C):ℝ) < (C.gateCount:ℝ) := by
  obtain ⟨cut,hcut⟩ := RepeatedGates.PhysicalBlocks.component_cut C
  have hl : ((SpanningDensity.crossed cut).card:ℝ) < δ*(n+1:ℕ) :=
    lt_of_not_ge fun h => he ⟨C,cut,h,ho⟩
  have hc : ((parts (circuitWord C)).card:ℝ) ≤ ((SpanningDensity.crossed cut).card:ℝ)+1 := by
    exact_mod_cast hcut
  have hm := repeat_budget (circuitWord C)
  rw [Fintype.card_fin,circuitWord_length] at hm
  have hh : ((n+2:ℕ):ℝ)+(redundant (circuitWord C):ℝ)≤
      (C.gateCount:ℝ)+((parts (circuitWord C)).card:ℝ) := by exact_mod_cast hm
  push_cast at hl hh ⊢
  linarith only [hl,hc,hh]

private theorem parameters (T : ℝ) (ha : 0 < A) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ∀ C : TwoQubitCircuit (n+2), κ ≤ overlapScore C t ω →
        (2-8*δ)*(n+2:ℕ) < (C.gateCount:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4/δ)
  have hB' : 0 < (B:ℝ) := lt_trans (by positivity) hB
  let W : ℝ := 2^B
  have hW : 0 < W := by unfold W;positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (W/δ)
  have hD' : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let p := δ/(W*(D*2))
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (2*W/δ) (2/δ))
  have hF := ae_all_iff.mpr (fun q : Fin D × Bool =>
    gaussian_missing q.1.val q.2 T ha hp hκ)
  filter_upwards [gaussian_uniform_cut_overlap (T:=T) ha hδ hκ,hF] with ω hcut hω
  filter_upwards [hcut,eventually_all.mpr hω,eventually_ge_atTop N₀] with n he hn hsize
  intro t ht C hfit
  let N : ℝ := (n+1:ℕ)
  have hN : 0 < N := by unfold N; positivity
  have hh := hN₀.le.trans (show (N₀:ℝ) ≤ N from Nat.cast_le.mpr (by omega))
  obtain ⟨s,hs,hc⟩ := nearby (circuitWord C) B (Nat.cast_pos.mp hD')
  rw [circuitWord_length] at hc
  let V := ∑ q, ((s q).card:ℝ)
  have hv : W*V ≤ δ*N := by
    have hj (q) : ((s q).card:ℝ) ≤ p*N := (lt_of_not_ge fun h =>
      hn q t ht ⟨C,s q,hs q,h,hfit⟩).le
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun q _ => hj q)) hW.le).trans_eq
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat]
    unfold p
    field_simp
  have hc' : (B:ℝ)*(N+1) ≤ B*(redundant (circuitWord C):ℝ)+2*(C.gateCount:ℝ)+
      B*W*(((n+1)/D:ℕ)+2+V) := by
    have hN' : N+1=((n+2:ℕ):ℝ) := by unfold N; push_cast;ring
    rw [hN']
    unfold W V
    exact_mod_cast hc
  rw [show ((n+2:ℕ):ℝ)=N+1 by unfold N;push_cast;ring]
  exact combine (U:=(((n+1)/D:ℕ):ℝ)) hB' hD' hW hN hδ ((div_le_iff₀ hδ).mp hB.le) ((div_le_iff₀ hδ).mp hD.le)
    ((div_le_iff₀ hδ).mp ((le_max_left ..).trans hh))
    ((div_le_iff₀ hδ).mp ((le_max_right ..).trans hh))
    (by unfold N; exact_mod_cast (Nat.div_mul_le_self (n+1) D)) hv
    (repeat_charge (he t ht) hfit) hc'

/-- On the same chain every positive fixed normalized trace overlap
forces at least (2−η)K gates. All pairs of wires are available. -/
theorem gaussian_twice :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η κ : ℝ, 0 < A → 0 < η → 0 < κ →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ C : TwoQubitCircuit (n+2),
        κ ≤ overlapScore C t ω → (2-η)*(n+2:ℕ) < (C.gateCount:ℝ) := by
  have h := ae_all_iff.mpr fun j : ℕ =>
    parameters ((j:ℝ)+1) (show 0 < 1/((j:ℝ)+1) by positivity)
      (show 0 < (1/((j:ℝ)+1))/8 by positivity) (show 0 < 1/((j:ℝ)+1) by positivity)
  filter_upwards [h] with ω hw
  intro A T η κ ha hη hκ
  obtain ⟨j,hj⟩ := exists_nat_gt (max T (max (1/A) (max (1/η) (1/κ))))
  have hh := hj.le.trans (le_add_of_nonneg_right zero_le_one)
  simp only [max_le_iff] at hh
  have hj' : 0 < (j:ℝ)+1 := by positivity
  have low (x : ℝ) (hx : 0 < x) (h : 1/x ≤ (j:ℝ)+1) : 1/((j:ℝ)+1) ≤ x := by
    rw [div_le_iff₀ hj',mul_comm]
    exact (div_le_iff₀ hx).mp h
  filter_upwards [hw j] with n hn
  intro t ht C ho
  have h' := hn t ⟨(low _ ha hh.2.1).trans ht.1,ht.2.trans hh.1⟩ C ((low _ hκ hh.2.2.2).trans ho)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (show 8*(1/((j:ℝ)+1)/8) ≤ η by linarith only [low _ hη hh.2.2.1]) _) (Nat.cast_nonneg _)).trans_lt h'

/-- The same assertion in the projective operator metric, including
the original tolerance of one tenth. -/
theorem gaussian_gate_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η ε : ℝ, 0 < A → 0 < η → ε^2 < 2 →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ s : ℕ,
        HasProjectiveCircuitApproximation (n+2) ε s
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) →
        (2-η)*(n+2:ℕ) < (s:ℝ) := by
  filter_upwards [gaussian_twice] with ω hω
  intro A T η ε ha hη hε
  filter_upwards [hω A T η (1-ε^2/2) ha hη (by linarith only [hε])] with n hn
  rintro t ht s ⟨z,hz,C,hC,hfit⟩
  exact (hn t ht C (overlap_of_fit _ _ (unitaryEvolution_mem_unitary
    (isSelfAdjoint_pathHamiltonian _) t) C.eval.property z hz hfit)).trans_le (Nat.cast_le.mpr hC)

#print axioms gaussian_twice
#print axioms gaussian_gate_floor

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers
