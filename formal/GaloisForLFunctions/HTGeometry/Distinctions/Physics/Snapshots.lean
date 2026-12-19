import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.PairList
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.OrderOne
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.HereditaryLocality

/-!
# Exact finite-time arithmetic tomography

Controlled survival probabilities at two times with irrational ratio
determine every projective spectral relation, with no spectral cutoff or
spacing hypothesis. Two rows of pair measurements per time suffice
adaptively. Any fixed list of pairs must cover every unordered pair,
even with every time available. Commensurate times have exact aliases.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling _root_.HTGeometry

variable {X : Type*} [Fintype X] {E F : X → ℝ} {t u : ℝ}

/-- Real probability in the original survival observable. -/
def snapshot (w E : X → ℝ) (t : ℝ) := (finiteSpectralSurvivalFidelity w E t).re

theorem wave_amplitude (w E : X → ℝ) (t : ℝ) :
    wave w E t = finiteSpectralSurvivalAmplitude w E t := by
  apply sum_congr rfl
  intro i _
  rw [phaseClockValue,mul_comm t]

theorem snapshot_eq (w E : X → ℝ) (t : ℝ) : snapshot w E t = survival w E t := by
  rw [snapshot,finiteSpectralSurvivalFidelity,survival,wave_amplitude,Complex.ofReal_re]

variable [DecidableEq X]

/-- A balanced superposition of two labelled energy levels. -/
theorem pair_snapshot (E : X → ℝ) (t : ℝ) (i j : X) :
    snapshot (pair i j) E t = reading t E i j := by
  rw [snapshot_eq,pair_survival]

def SamePairs (E F : X → ℝ) (t : ℝ) :=
  ∀ i j, snapshot (pair i j) E t = snapshot (pair i j) F t

theorem all_preparations_iff :
    (∀ w, Probability w → snapshot w E t = snapshot w F t) ↔ SamePairs E F t := by
  simp only [SamePairs,pair_snapshot]
  simp only [snapshot_eq,pair_complete]

/-- Equality of two rows at time t. -/
def SameRows (E F : X → ℝ) (t : ℝ) (a b : X) :=
  (∀ x, snapshot (pair x a) E t = snapshot (pair x a) F t) ∧
    ∀ x, snapshot (pair x b) E t = snapshot (pair x b) F t

/-- The second row at either time is selected from the first row
by the observed pivot test. The choice is independent of F. -/
theorem adaptive_sampling (ht : t ≠ 0) (hu : Irrational (u / t))
    (E : X → ℝ) (a : X) :
    ∃ b c, Pivot t E a b ∧ Pivot u E a c ∧
      ∀ F, SameRows E F t a b → SameRows E F u a c →
        projectiveSpectralRelationLattice E = projectiveSpectralRelationLattice F := by
  obtain ⟨b,p⟩ := exists_pivot t E a
  obtain ⟨c,q⟩ := exists_pivot u E a
  refine ⟨b,c,p,q,fun F r s => ?_⟩
  simp only [SameRows,pair_snapshot] at r s
  apply SetLike.ext
  intro z
  rw [mem_projectiveSpectralRelationLattice_iff,mem_projectiveSpectralRelationLattice_iff]
  exact and_congr_right fun hz => two_clocks ht hu p q r s hz

theorem two_snapshots [Nonempty X] (ht : t ≠ 0) (hu : Irrational (u / t))
    (r : SamePairs E F t) (s : SamePairs E F u) :
    projectiveSpectralRelationLattice E = projectiveSpectralRelationLattice F := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨b,c,_,_,h⟩ := adaptive_sampling ht hu E a
  exact h F ⟨fun i => r i a,fun i => r i b⟩ ⟨fun i => s i a,fun i => s i c⟩

private theorem pair_relation (E : X → ℝ) (x y : X) :
    Scalar.transfer x y ∈ projectiveSpectralRelationLattice E ↔ E x = E y := by
  rw [mem_projectiveSpectralRelationLattice_iff,SpectralCharacterBalanced,and_iff_right (Scalar.transfer_balanced x y)]
  simp [finiteTorusCharacterDetuning,Scalar.transfer,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero]

/-- Any omitted edge of a fixed list of pairs defeats recovery even if
arbitrary times may be queried. Conversely two fixed times suffice. -/
theorem fixed_list [Nonempty X] (R : X → X → Prop) :
    (∀ E F : X → ℝ, (∀ t i j, R i j → snapshot (pair i j) E t = snapshot (pair i j) F t) →
      projectiveSpectralRelationLattice E = projectiveSpectralRelationLattice F) ↔ Covers R := by
  constructor
  · intro all
    by_contra n
    obtain ⟨E,F,⟨x,y,a,b⟩,e⟩ := missed_list n
    have p := all E F (fun t i j m => by rw [snapshot_eq,snapshot_eq]; exact e t i j m)
    have q := (pair_relation E x y).mpr a
    rw [p] at q
    exact b ((pair_relation F x y).mp q)
  intro cover E F h
  have same (v : ℝ) : SamePairs E F v := by
    intro i j
    rw [pair_snapshot,pair_snapshot]
    exact pairs_of_cover cover v (fun x y a => by
      rw [← snapshot_eq,← snapshot_eq]
      exact h v x y a) i j
  exact two_snapshots (t := 1) (u := Real.sqrt 2) one_ne_zero
    (by rw [div_one]; exact irrational_sqrt_two) (same _) (same _)

private theorem phase_alias (ht : t ≠ 0) (hu : ¬Irrational (u / t)) :
    ∃ a b : ℝ, a ≠ b ∧ ∀ x : X, ∀ w : X → ℝ,
      (finiteSpectralSurvivalAmplitude w (fun i => if i = x then b else a) t =
        finiteSpectralSurvivalAmplitude w (fun _ => a) t) ∧
      (finiteSpectralSurvivalAmplitude w (fun i => if i = x then b else a) u =
        finiteSpectralSurvivalAmplitude w (fun _ => a) u) := by
  obtain ⟨a,b,e,n⟩ := Function.not_injective_iff.mp
    (mt (phaseClockPair_injective_iff_irrational ht).mp hu)
  refine ⟨a,b,n,fun x w => ?_⟩
  have f (v : ℝ) (h : phaseClockValue v a = phaseClockValue v b) :
      finiteSpectralSurvivalAmplitude w (fun i => if i = x then b else a) v =
        finiteSpectralSurvivalAmplitude w (fun _ => a) v := by
    rw [← wave_amplitude,← wave_amplitude]
    apply sum_congr rfl
    intro i _
    by_cases k : i = x
    · simp only [if_pos k,h]
    simp only [if_neg k]
  exact ⟨f _ (congrArg Prod.fst e),f _ (congrArg Prod.snd e)⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Finset (Finset V)}

/-- Any family containing constants is decidable from the full lattice,
by the singleton alternating coefficient tests. -/
theorem fits_lattice (hK : ∅ ∈ K) {A B : Finset V → ℝ}
    (e : projectiveSpectralRelationLattice A = projectiveSpectralRelationLattice B) :
    Fits K A ↔ Fits K B := by
  have test (D : Finset V → ℝ) :
      Fits K D ↔ ∀ s ∉ K, contrast s ∈ projectiveSpectralRelationLattice D := by
    rw [fits_iff]
    refine ⟨fun h s n => ⟨?_,h s n⟩,fun h s n => (h s n).2⟩
    exact contrast_balanced (nonempty_iff_ne_empty.mpr (fun q => n (q.symm ▸ hK)))
  rw [test,test,e]

private theorem spike_detuning (s : Finset V) (p : s.Nonempty) (a b : ℝ) :
    finiteTorusCharacterDetuning (contrast s) (fun i => if i = s then b else a) =
      ((-1 : ℝ) ^ s.card) * (b - a) := by
  have z : ∑ i, (contrast s i : ℝ) = 0 := by
    rw [← Int.cast_sum,show ∑ i, contrast s i = 0 from contrast_balanced p,Int.cast_zero]
  have point (i : Finset V) : (contrast s i : ℝ) * (if i = s then b else a) =
      (contrast s i : ℝ) * a + if i = s then (contrast s i : ℝ) * (b - a) else 0 := by
    split
    · ring
    rw [add_zero]
  simp only [finiteTorusCharacterDetuning,point,sum_add_distrib,← sum_mul,z,zero_mul,
    zero_add,sum_ite_eq',mem_univ,ite_true]
  simp [contrast]

/-- **Sharp time criterion.** Every proper monomial family containing
constants is decidable on all spectra exactly at irrational time ratio.
A rational ratio allows an exact alias even for all complex amplitudes. -/
theorem snapshot_decision (hK : ∅ ∈ K) (missing : ∃ s, s ∉ K) (ht : t ≠ 0) :
    (∀ A B : Finset V → ℝ, SamePairs A B t → SamePairs A B u → (Fits K A ↔ Fits K B)) ↔
      Irrational (u / t) := by
  constructor
  · intro all
    by_contra n
    obtain ⟨s,absent⟩ := missing
    have p := nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => absent (e.symm ▸ hK))
    obtain ⟨a,b,d,h⟩ := phase_alias (X := Finset V) ht n
    let A := fun _ : Finset V => a
    let B := fun i => if i = s then b else a
    have fits : Fits K A := by
      apply (fits_iff K A).mpr
      intro v q
      have r := contrast_balanced (nonempty_iff_ne_empty.mpr (show v ≠ ∅ from
        fun e => q (e.symm ▸ hK)))
      rw [finiteTorusCharacterDetuning]
      unfold A
      rw [← sum_mul,← Int.cast_sum,show ∑ i, contrast v i = 0 from r,Int.cast_zero,zero_mul]
    have e := all B A (fun i j => by
      unfold A B
      rw [snapshot,snapshot,finiteSpectralSurvivalFidelity,finiteSpectralSurvivalFidelity,
        (h s (pair i j)).1]) (fun i j => by
      unfold A B
      rw [snapshot,snapshot,finiteSpectralSurvivalFidelity,finiteSpectralSurvivalFidelity,
        (h s (pair i j)).2])
    have q := (fits_iff K B).mp (e.mpr fits) s absent
    unfold B at q
    rw [spike_detuning s p] at q
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr d.symm) q
  exact fun irr _ _ r s => fits_lattice hK (two_snapshots ht irr r s)

theorem snapshot_locality {k : ℕ} (q : k < Fintype.card V) (ht : t ≠ 0) :
    (∀ A B : Finset V → ℝ, SamePairs A B t → SamePairs A B u →
      (Fits (through V k) A ↔ Fits (through V k) B)) ↔ Irrational (u / t) := by
  apply snapshot_decision (by simp) _ ht
  exact ⟨univ,by simpa using q⟩

/-- One concrete pair of times, with both populations and pivots supplied.
No conditions on the spectrum, its gaps or its interaction family are needed. -/
theorem explicit_snapshots (A : Finset V → ℝ) :
    (∀ i j : Finset V, Probability (pair i j)) ∧
    ∃ b c, Pivot 1 A ∅ b ∧ Pivot (Real.sqrt 2) A ∅ c ∧
      ∀ B, SameRows A B 1 ∅ b → SameRows A B (Real.sqrt 2) ∅ c →
        projectiveSpectralRelationLattice A = projectiveSpectralRelationLattice B ∧
        ∀ m, ResolvedReplicaDetects A m = ResolvedReplicaDetects B m := by
  obtain ⟨b,c,p,q,h⟩ := adaptive_sampling (t := 1) (u := Real.sqrt 2) one_ne_zero
    (by rw [div_one]; exact irrational_sqrt_two) A ∅
  refine ⟨pair_probability,b,c,p,q,fun B r s => ⟨h B r s,fun m => ?_⟩⟩
  funext z
  apply propext
  rw [resolvedReplicaDetects_iff_relation_and_height_le,
    resolvedReplicaDetects_iff_relation_and_height_le,h B r s]

#print axioms explicit_snapshots
#print axioms pair_snapshot
#print axioms all_preparations_iff
#print axioms adaptive_sampling
#print axioms two_snapshots
#print axioms fixed_list
#print axioms snapshot_decision
#print axioms snapshot_locality

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
