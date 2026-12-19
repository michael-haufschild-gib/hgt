import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.FiniteCover
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarInverse
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.HereditaryLocality

/-!
# Information retained by permutation averaging

Averaging each resolved detector over all assignments of energy labels
keeps exactly the projective relation lattice up to a single permutation.
A one-sided loss of relations remains visible even at a fixed order.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Scalar

variable {X : Type*} [Fintype X] [DecidableEq X] {E F : X → ℝ} {m : ℕ}

/-- Unnormalized permutation average of one resolved detector. -/
def permutationCount (E : X → ℝ) (m : ℕ) (z : X → ℤ) : ℝ :=
  ∑ π : Equiv.Perm X, if ResolvedReplicaDetects (E ∘ π) m z then 1 else 0

theorem permutation_invariant (E : X → ℝ) (σ : Equiv.Perm X) (m : ℕ) (z : X → ℤ) :
    permutationCount (E ∘ σ) m z = permutationCount E m z :=
  Equiv.sum_comp (Equiv.mulLeft σ) fun π : Equiv.Perm X =>
    if ResolvedReplicaDetects (E ∘ π) m z then (1 : ℝ) else 0

omit [DecidableEq X] in
theorem uniform_amplitude (E : X → ℝ) (σ : Equiv.Perm X) (a t : ℝ) :
    finiteSpectralSurvivalAmplitude (fun _ => a) (E ∘ σ) t =
      finiteSpectralSurvivalAmplitude (fun _ => a) E t :=
  Equiv.sum_comp σ fun x => (a : ℂ) * Complex.exp (((E x * t : ℝ) : ℂ) * Complex.I)

private theorem permutation_sub
    (h : ∀ z, ResolvedReplicaDetects E m z → ResolvedReplicaDetects F m z)
    (z : X → ℤ) (π : Equiv.Perm X) :
    ResolvedReplicaDetects (E ∘ π) m z → ResolvedReplicaDetects (F ∘ π) m z := by
  intro a
  have e : ResolvedReplicaDetects E m (send π z) :=
    ⟨send_realizes _ a.1,by rw [send_detuning]; exact a.2⟩
  exact ⟨a.1,(send_detuning _ _ _).symm.trans (h _ e).2⟩

/-- Under a one-sided change, a strict loss cannot disappear in the average. -/
theorem permutation_nested
    (h : ∀ z, ResolvedReplicaDetects E m z → ResolvedReplicaDetects F m z) :
    (∀ z, permutationCount E m z = permutationCount F m z) ↔
      ResolvedReplicaDetects E m = ResolvedReplicaDetects F m := by
  constructor
  · intro avg
    funext z
    apply propext
    refine ⟨h z,fun b => ?_⟩
    have le (π : Equiv.Perm X) (_ : π ∈ univ) :
        (if ResolvedReplicaDetects (E ∘ π) m z then (1 : ℝ) else 0) ≤
        if ResolvedReplicaDetects (F ∘ π) m z then 1 else 0 := by
      by_cases a : ResolvedReplicaDetects (E ∘ π) m z
      · rw [if_pos a,if_pos (permutation_sub h z π a)]
      rw [if_neg a]
      split
      · exact zero_le_one
      exact le_rfl
    have e := (sum_eq_sum_iff_of_le le).mp (avg z) 1 (mem_univ _)
    change (if ResolvedReplicaDetects E m z then (1 : ℝ) else 0) =
      (if ResolvedReplicaDetects F m z then 1 else 0) at e
    by_contra n
    rw [if_neg n,if_pos b] at e
    exact zero_ne_one e
  intro eq z
  apply sum_congr rfl
  intro π _
  have a := permutation_sub h z π
  have b := permutation_sub (E := F) (F := E) (m := m) (fun _ u => eq.symm ▸ u) z π
  simp only [show ResolvedReplicaDetects (E ∘ π) m z ↔
    ResolvedReplicaDetects (F ∘ π) m z from ⟨a,b⟩]

private theorem permutation_pos (E : X → ℝ) (m : ℕ) (z : X → ℤ) :
    0 < permutationCount E m z ↔ ∃ π : Equiv.Perm X, ResolvedReplicaDetects (E ∘ π) m z := by
  constructor
  · intro p
    by_contra n
    unfold permutationCount at p
    exact p.ne' (sum_eq_zero fun π _ => if_neg fun a => n ⟨π,a⟩)
  rintro ⟨π,a⟩
  unfold permutationCount
  refine sum_pos' (fun _ _ => ?_) ⟨π,mem_univ _,?_⟩
  · split
    · exact zero_le_one
    exact le_rfl
  rw [if_pos a]
  exact zero_lt_one

/-- Every relation admitting some relabelling into F implies one
simultaneous relabelling for all of them. -/
private theorem fixed_permutation [Nonempty X]
    (h : ∀ m z, permutationCount E m z = permutationCount F m z) :
    ∃ π : Equiv.Perm X, ∀ z, z ∈ projectiveSpectralRelationLattice E →
      z ∈ projectiveSpectralRelationLattice (F ∘ π) := by
  let B := fun π : Equiv.Perm X => observable (F ∘ π)
  have hit (z : X → ℤ) (a : Accept (observable E) z) : ∃ π, B π z = 0 := by
    let n := spectralCharacterPositiveMass z
    have b : ResolvedReplicaDetects E n z :=
      (resolvedReplicaDetects_iff_relation_and_height_le _ _ _).mpr ⟨a,le_rfl⟩
    have p := (permutation_pos E n z).mpr ⟨1,b⟩
    rw [h n z] at p
    obtain ⟨π,t⟩ := (permutation_pos F n z).mp p
    exact ⟨π,t.2⟩
  obtain ⟨π,t⟩ := finite_cover hit
  exact ⟨π,fun z a => ⟨a.1,t z a⟩⟩

/-- Equality of the permutation-averaged hierarchy is exactly equality
of projective relation lattices after one global relabelling. -/
theorem permutation_iff :
    (∀ m z, permutationCount E m z = permutationCount F m z) ↔
      ∃ π : Equiv.Perm X, projectiveSpectralRelationLattice E =
        projectiveSpectralRelationLattice (F ∘ π) := by
  by_cases hX : Nonempty X
  swap
  · have d : E = F := funext fun x => (hX ⟨x⟩).elim
    subst F
    exact ⟨fun _ => ⟨1,rfl⟩,fun _ _ _ => rfl⟩
  constructor
  · intro h
    obtain ⟨π,sub⟩ := fixed_permutation h
    have eq (m : ℕ) : ResolvedReplicaDetects E m = ResolvedReplicaDetects (F ∘ π) m := by
      refine (permutation_nested (E := E) (F := F ∘ π) (m := m) ?_).mp ?_
      · intro z a
        rw [resolvedReplicaDetects_iff_relation_and_height_le] at a ⊢
        exact ⟨sub _ a.1,a.2⟩
      intro z
      rw [permutation_invariant,h]
    refine ⟨π,?_⟩
    apply SetLike.ext
    intro z
    have d := congrFun (eq (spectralCharacterPositiveMass z)) z
    apply eq_iff_iff.mp
    simpa only [resolvedReplicaDetects_iff_relation_and_height_le,le_refl,and_true] using d
  rintro ⟨π,e⟩ m z
  have a : ResolvedReplicaDetects E m = ResolvedReplicaDetects (F ∘ π) m := by
    funext y
    apply propext
    rw [resolvedReplicaDetects_iff_relation_and_height_le,
      resolvedReplicaDetects_iff_relation_and_height_le,e]
  rw [← permutation_invariant F π]
  exact (permutation_nested (E := E) (F := F ∘ π) (m := m) (fun _ u => a ▸ u)).mpr a z

/-- Exchanging just two configurations takes an additive spectrum
to one with a nonzero full-order interaction. Both the entire uniform
amplitude and every permutation-averaged detector stay fixed. -/
theorem maximal_relabelling (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    ∃ A B : Finset V → ℝ,
      (∀ k, 1 ≤ k → Fits (through V k) A) ∧
      (∀ k, k < Fintype.card V → ¬Fits (through V k) B) ∧
      (∀ a t, finiteSpectralSurvivalAmplitude (fun _ => a) B t =
        finiteSpectralSurvivalAmplitude (fun _ => a) A t) ∧
      ∀ m z, permutationCount B m z = permutationCount A m z := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  let U : Finset V := univ
  let v := U.erase i
  have hi : i ∈ U := mem_univ _
  have hv : i ∉ v := notMem_erase _ _
  have d : v ≠ U := fun e => hv (e.symm ▸ hi)
  let A := energy ({{i}} : Finset (Finset V)) (fun _ => 1)
  let B := A ∘ Equiv.swap U v
  have evalA (x) : A x = if i ∈ x then 1 else 0 := by
    simp only [A,energy,sum_singleton,singleton_subset_iff]
  have fits (k : ℕ) (p : 1 ≤ k) : Fits (through V k) A := by
    apply (fits_iff _ _).mpr
    intro s n
    have neq : s ≠ {i} := fun e => n (by simp [e,p])
    have t : s ∉ ({{i}} : Finset (Finset V)) := by simpa only [mem_singleton] using neq
    unfold A
    rw [contrast_detuning,if_neg t]
  refine ⟨A,B,fits,?_,uniform_amplitude A _,permutation_invariant A _⟩
  have n : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have miss (k) (a : k < Fintype.card V) : U ∉ through V k := by simpa [U] using a
  have zero := (fits_iff _ _).mp (fits 1 le_rfl) U (miss 1 n)
  have eq : finiteTorusCharacterDetuning (contrast U) B -
      finiteTorusCharacterDetuning (contrast U) A =
      (contrast U v : ℝ) - (contrast U U : ℝ) := by
    have split (x) : (contrast U x : ℝ) * B x - (contrast U x : ℝ) * A x =
        (if x = v then (contrast U x : ℝ) else 0) -
        if x = U then (contrast U x : ℝ) else 0 := by
      by_cases a : x = v
      · subst x
        simp [B,evalA,hi,hv,d]
      by_cases b : x = U
      · subst x
        simp [B,evalA,hi,hv,d.symm]
      simp [B,a,b,Equiv.swap_apply_of_ne_of_ne b a]
    rw [finiteTorusCharacterDetuning,finiteTorusCharacterDetuning,← sum_sub_distrib]
    simp only [split,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have c : U.card = v.card + 1 := by
    have q : v.card = U.card - 1 := card_erase_of_mem hi
    have a : 0 < U.card := card_pos.mpr ⟨i,hi⟩
    omega
  have s : v ⊆ U := subset_univ _
  have opp : (contrast U U : ℝ) = -(contrast U v : ℝ) := by
    simp only [contrast,if_pos s,if_pos (Subset.refl U),c,pow_succ,Int.cast_neg,
      mul_neg,mul_one]
  have nz : (contrast U v : ℝ) ≠ 0 := by
    rw [contrast,if_pos s]
    exact Int.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  intro k a h
  have z := (fits_iff _ _).mp h U (miss k a)
  exact nz (by linarith only [eq,z,zero,opp])

#print axioms maximal_relabelling
#print axioms uniform_amplitude
#print axioms permutation_nested
#print axioms permutation_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
