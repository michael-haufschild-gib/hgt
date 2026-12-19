import GaloisForLFunctions.HTGeometry.Distinctions.OtherDetectors

/-!
# Which measurements determine every discrepancy?

For each set of readings keep the total on the all-absent answer.
We only need these measurements on the shattered sets. They tell
which observations detect a discrepancy and determine all the
weights, even with coefficients in an arbitrary abelian group.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

def moment (w : Set I → R) (A : Set I) := total w (block entry A ∅)

theorem detects_moment (k : moment w A ≠ 0) : Detects entry w A := ⟨∅,k⟩

theorem essential_moment (k : Essential entry w A) : moment w A ≠ 0 := by
  obtain ⟨S,d⟩ := k.1
  have b : cell entry A S (pattern entry A S ∅) = block entry A ∅ := by
    ext T
    exact eq_comm.trans (full_block_iff small S ∅ T).symm
  have r : excess entry w A S (pattern entry A S ∅) ≠ 0 := by
    rw [k.alternating]
    split
    · exact d
    exact neg_ne_zero.mpr d
  rw [excess,b] at r
  exact r

theorem moment_test (t : Supported C w) :
    Detects entry w A ↔ ∃ B ∈ shattered C, B ⊆ A ∧ moment w B ≠ 0 := by
  constructor
  · intro d
    obtain ⟨B,l,_,k⟩ := d.reduce
    exact ⟨B,supported_shatters t k,l,essential_moment k⟩
  rintro ⟨B,_,l,k⟩
  exact (detects_moment k).mono l

omit [Fintype I] in
theorem all_read (S : Set I) : block entry Set.univ S = {S} := by
  ext T
  rw [match_iff,Set.mem_singleton_iff]
  exact ⟨fun k => Set.ext fun i => k i (Set.mem_univ _),by rintro rfl _ _; exact Iff.rfl⟩

theorem full_iff : Detects entry w Set.univ ↔ w ≠ 0 := by
  constructor
  · rintro ⟨S,k⟩ v
    exact k (by rw [all_read,total_one,v]; rfl)
  intro k
  by_contra n
  apply k
  funext S
  exact by_contra fun m => n ⟨S,by rw [all_read,total_one]; exact m⟩

theorem moment_zero (A : Set I) : moment (0 : Set I → R) A = 0 := by
  simp [moment,total]

theorem moment_sum (w v : Set I → R) (A : Set I) :
    moment (w+v) A = moment w A + moment v A := by
  unfold moment total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.add_apply]
  split
  · rfl
  exact (add_zero _).symm

theorem moment_sub (w v : Set I → R) (A : Set I) :
    moment (w-v) A = moment w A - moment v A := by
  rw [← add_sub_cancel_right (moment (w-v) A) (moment v A),
    ← moment_sum,sub_add_cancel]

omit [Fintype I] in
theorem Supported.add (s : Supported C w) (t : Supported C v) : Supported C (w+v) :=
  fun S n => by rw [Pi.add_apply,s _ n,t _ n,add_zero]

omit [Fintype I] in
theorem Supported.sub (s : Supported C w) (t : Supported C v) : Supported C (w-v) :=
  fun S n => by rw [Pi.sub_apply,s _ n,t _ n,sub_self]

theorem moment_ext (s : Supported C w) (t : Supported C v)
    (k : ∀ A ∈ shattered C, moment w A = moment v A) : w = v := by
  by_contra n
  obtain ⟨A,i,_,p⟩ := (moment_test (s.sub t)).mp
    (full_iff.mpr (fun e => n (sub_eq_zero.mp e)))
  exact p (by rw [moment_sub,k _ i,sub_self])

def expand (z : C → R) (S : Set I) : R := if p : S ∈ C then z ⟨S,p⟩ else 0

omit [Fintype I] in
theorem expand_supported (z : C → R) : Supported C (expand z) :=
  fun _ n => dif_neg n

omit [Fintype I] in
theorem expand_apply (z : C → R) (S : C) : expand z S.val = z S :=
  dif_pos S.property

omit [Fintype I] in
theorem from_supported (s : Supported C w) :
    expand (fun S : C => w S.val) = w := by
  funext T
  unfold expand
  split
  · rfl
  next n => exact (s T n).symm

def samples (z : C → R) (A : shattered C) := moment (expand z) A.val

theorem samples_injective : Function.Injective (samples (C := C) (R := R)) := by
  intro z y e
  have k := moment_ext (expand_supported z) (expand_supported y)
    (fun _ a => congrFun e ⟨_,a⟩)
  funext S
  rw [← expand_apply z S,← expand_apply y S,k]

#print axioms essential_moment
#print axioms moment_test
#print axioms full_iff
#print axioms moment_sum
#print axioms moment_sub
#print axioms moment_ext
#print axioms samples_injective

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
