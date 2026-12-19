import GaloisForLFunctions.HTGeometry.Distinctions.NonnegativeErasures

/-!
# Random completion by a default population

The output draws its exterior from a fixed population and
its retained part from the input. Every marginal is an
explicit product, including with signed coefficients.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

abbrev mass (w : Set I → R) (A T : Set I) := total w (block entry A T)

theorem mass_empty (w : Set I → R) (T : Set I) : mass w ∅ T = moment w ∅ := by
  have h : block entry ∅ T = block entry ∅ (∅ : Set I) :=
    Set.ext fun _ => iff_of_true (fun _ k => k.elim) (fun _ k => k.elim)
  rw [mass,h]; rfl

theorem mass_full (w : Set I → R) (T : Set I) : mass w Set.univ T = w T := by
  rw [mass,all_read,total_one]

def mix (μ : Set I → R) (A : Set I) (w : Set I → R) (T : Set I) :=
  ∑ o, μ o * send (patch A o) w T

theorem mass_many (v : Set I → Set I → R) (μ : Set I → R) (B T : Set I) :
    mass (fun x => ∑ o, μ o * v o x) B T = ∑ o, μ o * mass (v o) B T := by
  unfold mass total
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun o x => μ o * (if x ∈ block entry B T then v o x else 0))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ block entry B T
  · simp only [if_pos h]
  simp only [if_neg h,mul_zero,Finset.sum_const_zero]

theorem mass_mix (μ w : Set I → R) (A B T : Set I) :
    mass (mix μ A w) B T = mass μ (B \ A) T * mass w (A ∩ B) T := by
  unfold mix
  rw [mass_many (fun o => send (patch A o) w)]
  unfold mass
  simp only [sent]
  unfold total
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  split
  · rfl
  rw [mul_zero,zero_mul]

theorem mix_at (μ w : Set I → R) (A T : Set I) :
    mix μ A w T = mass μ Aᶜ T * mass w A T := by
  rw [← mass_full (mix _ _ _),mass_mix,show Set.univ \ A = Aᶜ by ext; simp,Set.inter_univ]

theorem mix_supported (a : ∀ o, μ o ≠ 0 → Allowed C A o)
    (s : Supported C w) : Supported C (mix μ A w) := by
  intro T n
  apply Finset.sum_eq_zero
  intro o _
  by_cases z : μ o = 0
  · rw [z,zero_mul]
  rw [send_supported s (a _ z) T n,mul_zero]

theorem mix_erases (a : ∀ o, μ o ≠ 0 → Allowed C A o)
    (m : moment μ ∅ = 1) : Erases C A (mix μ A) := by
  refine ⟨fun _ s => mix_supported a s,fun w _ T => ?_,fun B _ _ _ _ h T => ?_⟩
  · change mass _ _ _ = _
    rw [mass_mix,Set.sdiff_self,Set.inter_self,mass_empty,m,one_mul]
  change mass _ _ _ = mass _ _ _
  rw [mass_mix,mass_mix]
  exact congrArg _ (h T)

#print axioms mass_empty
#print axioms mass_full
#print axioms mass_many
#print axioms mass_mix
#print axioms mix_at
#print axioms mix_supported
#print axioms mix_erases

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
