import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Compression
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GapProfile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.GaussianMedian

/-! # Many unresolved levels force locally invisible doublets

Remove the few levels with large charge. A maximal matching in
the remaining gap graph has endpoints covering all remaining edges. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}
open PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open private discard_exists from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GapProfile
variable {I : Type} [Fintype I] [DecidableEq I]

def apart (p q : I × I) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

omit [Fintype I] [DecidableEq I] in
private theorem reverse {p q : I × I} (h : apart p q) : apart q p :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

def separatePairs (M : Finset (I × I)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → apart p q

def ends (M : Finset (I × I)) := M.image Prod.fst ∪ M.image Prod.snd

omit [Fintype I] in
theorem ends_bound (M : Finset (I × I)) : (ends M).card ≤ M.card+M.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

private theorem packing (P : I → I → Prop) :
    ∃ M : Finset (I × I), separatePairs M ∧ (∀ p ∈ M, P p.1 p.2) ∧
      ∀ i ∉ ends M, ∀ k ∉ ends M, ¬P i k := by
  classical
  let S := (univ : Finset (I × I)).powerset.filter fun M =>
    separatePairs M ∧ ∀ p ∈ M, P p.1 p.2
  have hs : S.Nonempty := ⟨∅,by simp [S,separatePairs]⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image S Finset.card hs
  obtain ⟨hsep,hgood⟩ := (mem_filter.mp hM).2
  refine ⟨M,hsep,hgood,?_⟩
  intro i hi k hk h
  have outside (p) (hp : p ∈ M) : apart (i,k) p :=
    ⟨fun he => hi (mem_union_left _ (mem_image.mpr ⟨p,hp,he.symm⟩)),
     fun he => hi (mem_union_right _ (mem_image.mpr ⟨p,hp,he.symm⟩)),
     fun he => hk (mem_union_left _ (mem_image.mpr ⟨p,hp,he.symm⟩)),
     fun he => hk (mem_union_right _ (mem_image.mpr ⟨p,hp,he.symm⟩))⟩
  have hn : (i,k) ∉ M := fun hm => (outside _ hm).1 rfl
  have he : insert (i,k) M ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
    · intro p hp q hq hne
      rcases mem_insert.mp hp with rfl|hp
      · rcases mem_insert.mp hq with rfl|hq
        · exact (hne rfl).elim
        exact outside q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact reverse (outside p hp)
      exact hsep _ hp _ hq hne
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact h
    exact hgood p hp
  have hd := hmax _ he
  rw [card_insert_of_notMem hn] at hd
  exact Nat.not_succ_le_self _ hd

omit [DecidableEq I] in
theorem heavy_bound {C : I → ℝ} {W δ : ℝ} (hn : ∀ i, 0 ≤ C i) (hs : ∑ i, C i ≤ W)
    (hd : 0 < δ) : (univ.filter fun i => δ ≤ C i).card ≤ ⌊W/δ⌋₊ := by
  let B := univ.filter fun i => δ ≤ C i
  apply Nat.le_floor
  rw [le_div_iff₀ hd]
  calc
    (B.card:ℝ)*δ = ∑ _i ∈ B, δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, C i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, C i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
    _ ≤ W := hs

/-- Both orientations of every doublet have small total local defect.
Different doublets have no common eigenline. -/
def Doublets (x : Coeff n) (b δ : ℝ) (M : Finset (Index n × Index n)) : Prop :=
  separatePairs M ∧ ∀ p ∈ M, p.1 ≠ p.2 ∧ |energies x p.1 - energies x p.2| < b ∧
    defect x p.1 p.2 < δ ∧ defect x p.2 p.1 < δ

variable [Nonempty I]

private theorem discarded (E : I → ℝ) (b : ℝ) (S : Finset I)
    (h : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → b ≤ |E i - E j|) :
    unresolvedCount E b ≤ S.card :=
  Nat.find_min' (discard_exists E b) ⟨S,rfl,h⟩

/-- Cover the gap graph with the charged vertices and both
endpoints of every edge of a remaining maximal matching. -/
theorem light_matching (E C : I → ℝ) (b δ : ℝ) :
    ∃ M : Finset (I × I), separatePairs M ∧
      (∀ p ∈ M, p.1 ≠ p.2 ∧ |E p.1-E p.2| < b ∧ C p.1 < δ ∧ C p.2 < δ) ∧
      unresolvedCount E b ≤ (univ.filter fun i => δ ≤ C i).card+(M.card+M.card) := by
  let B := univ.filter fun i => δ ≤ C i
  let P i k := i ≠ k ∧ |E i-E k| < b ∧ i ∉ B ∧ k ∉ B
  have small (i) (hi : i ∉ B) : C i < δ :=
    lt_of_not_ge fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  obtain ⟨M,hm,hg,he⟩ := packing P
  refine ⟨M,hm,?_,?_⟩
  · intro p hp
    obtain ⟨hne,hb,hi,hk⟩ := hg p hp
    exact ⟨hne,hb,small _ hi,small _ hk⟩
  refine (discarded E b (B ∪ ends M) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add le_rfl (ends_bound M)))
  intro i hi k hk hne
  rw [mem_union,not_or] at hi hk
  exact le_of_not_gt fun ht => he i hi.2 k hk.2 ⟨hne,ht,hi.1,hk.1⟩

theorem Covered.doublets {x : Coeff n} {b W δ : ℝ} (h : Covered x b W) (hd : 0 < δ) :
    ∃ M, Doublets x b δ M ∧ unresolvedCount (energies x) b ≤ ⌊W/δ⌋₊+M.card+M.card := by
  obtain ⟨C,hn,hs,hc⟩ := h
  obtain ⟨M,hm,hg,he⟩ := light_matching (energies x) C b δ
  refine ⟨M,⟨hm,?_⟩,?_⟩
  · intro p hp
    obtain ⟨hne,hb,hi,hk⟩ := hg p hp
    refine ⟨hne,hb,(hc _ _ hne hb.le).trans_lt hi,?_⟩
    rw [abs_sub_comm] at hb
    exact (hc _ _ hne.symm hb.le).trans_lt hk
  rw [add_assoc]
  exact he.trans (Nat.add_le_add (heavy_bound hn hs hd) le_rfl)
end

/-! ## A large maximum above the physical median requires invisible pairs

The same Hamiltonian, circuit convention and tolerance enter both
statistics. The two-level tests involve every physical Pauli term. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}
open PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding

def priced (K s r : ℕ) (g : ℝ) :=
  let b := r*(35*2^K)+windowGateBound K (resolvingWindow g)
  localizedBudget K (b+((s+s)+(s+s))+b)

theorem priced_mono (K s : ℕ) (g : ℝ) {r q : ℕ} (h : r ≤ q) :
    priced K s r g ≤ priced K s q g := by
  dsimp only [priced,localizedBudget]
  gcongr

/-- Allow all bandwidths in a countable table fixed before the draw.
The tolerance for local defects may be chosen after observing the
entire Hamiltonian and the actual maximum. -/
theorem gaussian_doublets (g : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let x := draw (k+1) ω
      let H := generator x
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2 ≤ K := by dsimp only [K]; omega
      let s := upperMedian hK e V
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ r, 0 < g k r → ∀ δ > (0:ℝ),
          ∃ M, Doublets x (g k r) δ M ∧ m ≤ priced K s
            (⌊bound (k+1) r (g k r)/δ⌋₊+M.card+M.card) (g k r) := by
  filter_upwards [gaussian_compressions g,gaussian_maximum_from_median_and_spacing] with ω hω hs
  filter_upwards [hω,hs] with k hk hw
  intro K x H V e hK s
  obtain ⟨m,hm,hmax,hb⟩ := hw
  refine ⟨m,hm,hmax,fun r hr δ hd => ?_⟩
  obtain ⟨M,hM,hn⟩ := (hk r hr).doublets hd
  exact ⟨M,hM,(hb _ hr).trans (priced_mono K s (g k r) hn)⟩
end

#print axioms Covered.doublets
#print axioms gaussian_doublets
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
