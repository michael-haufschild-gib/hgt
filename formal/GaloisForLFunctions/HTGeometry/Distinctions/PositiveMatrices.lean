import GaloisForLFunctions.HTGeometry.Distinctions.DefaultColumns

/-!
# All positive matrices that erase one region

On admissible records linear erasure is an independent draw
of a common missing part. The exterior probabilities are unique.
Keeping a full default distribution is convenient, and its
unused coordinates do not affect the operation.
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

def ByMatrix (C : Set (Set I)) (p : (Set I → R) → Set I → R) :=
  ∃ M : Set I → Set I → R, ∀ w, Supported C w → ∀ T, p w T = ∑ S, w S * M S T

theorem ByMatrix.expand (a : ByMatrix C p) (s : Supported C w) (T : Set I) :
    p w T = ∑ S, w S * p (pointMass S 1) T := by
  obtain ⟨M,t⟩ := a
  rw [t w s]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases d : S ∈ C
  · rw [t _ (point_supported d _),Finset.sum_eq_single S]
    · simp [pointMass]
    · intro U _ n
      simp [pointMass,Ne.symm n]
    exact fun h => (h (Finset.mem_univ _)).elim
  rw [s S d,zero_mul,zero_mul]

theorem ByMatrix.ext (a : ByMatrix C p) (b : ByMatrix C q)
    (h : ∀ S ∈ C, p (pointMass S 1) = q (pointMass S 1)) (s : Supported C w) : p w = q w := by
  funext T
  rw [a.expand s,b.expand s]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases d : S ∈ C
  · rw [h S d]
  rw [s S d,zero_mul,zero_mul]

theorem by_matrix (μ : Set I → R) (A : Set I) : ByMatrix C (mix μ A) := by
  refine ⟨fun S T => if S ∈ block entry A T then mass μ Aᶜ T else 0,fun w _ T => ?_⟩
  rw [mix_at]
  unfold mass total
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases d : S ∈ block entry A T <;> simp [d,mul_comm]

theorem same_exterior (s : C.Nonempty) :
    (∀ w, Supported C w → mix μ A w = mix ν A w) ↔ Agree μ ν Aᶜ := by
  constructor
  · intro k T
    obtain ⟨S,t⟩ := s
    have e := congrArg (fun w => mass w Aᶜ T) (k _ (point_supported t 1))
    change mass (mix _ _ _) _ _ = mass (mix _ _ _) _ _ at e
    have u : Aᶜ \ A = Aᶜ := by ext; simp
    rw [mass_mix,mass_mix,u,Set.inter_compl_self,mass_empty,point_empty,mul_one,mul_one] at e
    exact e
  intro a w _
  funext T
  rw [mix_at,mix_at,show mass μ Aᶜ T = mass ν Aᶜ T from a T]

variable [LinearOrder R] [IsStrictOrderedRing R]

def Noise (C : Set (Set I)) (A : Set I) (μ : Set I → R) :=
  Positive μ ∧ moment μ ∅ = 1 ∧ ∀ o, μ o ≠ 0 → Allowed C A o

theorem of_noise (n : Noise C A μ) :
    ByMatrix C (mix μ A) ∧ PositiveErase C A (mix μ A) :=
  ⟨by_matrix _ _,(mix_erases n.2.2 n.2.1).positive (fun _ _ t => mix_positive n.1 t _)⟩

theorem matrix_iff (s : C.Nonempty) :
    ByMatrix C p ∧ PositiveErase C A p ↔
      ∃ μ, Noise C A μ ∧ ∀ w, Supported C w → p w = mix μ A w := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨S,t⟩ := s
    exact ⟨_,b.noise t,fun _ v => a.ext (by_matrix _ _)
      (fun _ u => b.row u (point_supported t _) (point_positive _ zero_le_one) (point_empty _ _)) v⟩
  rintro ⟨μ,n,h⟩
  obtain ⟨⟨M,k⟩,t⟩ := of_noise n
  refine ⟨⟨M,fun w a T => (congrFun (h w a) T).trans (k w a T)⟩,fun w a b => ?_,
    fun B w v a b c d z => ?_⟩
  · rw [h w a]; exact t.1 _ a b
  rw [h w a,h v b]
  exact t.2 _ _ _ a b c d z

#print axioms ByMatrix.expand
#print axioms ByMatrix.ext
#print axioms by_matrix
#print axioms same_exterior
#print axioms of_noise
#print axioms matrix_iff

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
