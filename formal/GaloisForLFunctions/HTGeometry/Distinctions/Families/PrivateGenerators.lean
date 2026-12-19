import GaloisForLFunctions.HTGeometry.Distinctions.Families.SymmetricIncidence

/-!
# Counting excess by subunions with private entries

Distinct subunions missing a fixed neighbour certify an excess at a
looped vertex. A private position per generator guarantees distinctness.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {G : I → Set I} {A B : Set I} {j z : I}

def subunion (G : I → Set I) (A : Set I) := {x | ∃ a ∈ A, x ∈ G a}

def PrivateEntries (G : I → Set I) (A : Set I) :=
  ∀ a ∈ A, ∃ x ∈ G a, ∀ b ∈ A, x ∈ G b → b = a

theorem subunion_mem (G : I → Set I) (A : Set I) : subunion G A ∈ generated G := by
  rintro _ ⟨i,p,b⟩
  exact ⟨i,b,fun _ q => ⟨i,p,q⟩⟩

theorem PrivateEntries.injective (h : PrivateEntries G A) :
    Set.InjOn (subunion G) (𝒫 A) := by
  have f (B C : Set I) (b : B ⊆ A) (c : C ⊆ A) (l : subunion G B ⊆ subunion G C) :
      B ⊆ C := by
    intro i p
    obtain ⟨x,z,r⟩ := h i (b p)
    obtain ⟨k,q,t⟩ := l (show x ∈ subunion G B from ⟨i,p,z⟩)
    exact r k (c q) t ▸ q
  exact fun B b C c e => Set.Subset.antisymm (f B C b c e.le) (f C B c b e.ge)

variable [Finite I]

/-- Each subunion with a neighbour of j among its generator labels covers
j. All subunions miss z, so these contributions are genuine excess. -/
theorem SymmetricTable.private_bound (h : SymmetricTable G) (p : j ∈ G j)
    (v : z ∈ G j) (n : ∀ a ∈ A, z ∉ G a) (r : PrivateEntries G A) :
    (generated G).ncard + 2 ^ A.ncard ≤
      2 * frequency (generated G) j + 2 ^ (A \ G j).ncard := by
  let D := 𝒫 A \ 𝒫 (A \ G j)
  have b : D.ncard ≤ (affirmative (generated G) j \ containing (generated G) (G j)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (subunion G) ?_
      (fun _ a _ c e => r.injective a.1 c.1 e)
    intro B s
    have l : B ⊆ A := s.1
    refine ⟨⟨subunion_mem G B,?_⟩,fun q => ?_⟩
    · by_contra w
      exact s.2 (show B ⊆ A \ G j from fun a t =>
        ⟨l t,fun m => w ⟨a,t,(h j a).mp m⟩⟩)
    obtain ⟨a,t,m⟩ := q.2 v
    exact n a (l t) m
  have l : 𝒫 (A \ G j) ⊆ 𝒫 A := fun _ t => Set.Subset.trans t Set.sdiff_subset
  have w := Set.ncard_sdiff_add_ncard_of_subset l
  rw [Set.ncard_powerset,Set.ncard_powerset] at w
  have e := h.excess p
  unfold D at b
  omega

/-- If neighbourhoods through j only meet at j, all but its own have
private entries as soon as those neighbourhoods are nontrivial. -/
theorem SymmetricTable.linear_bound (h : SymmetricTable G) (p : j ∈ G j)
    (wide : ∀ i ∈ G j, ∃ x ∈ G i, x ≠ j)
    (thin : ∀ a ∈ G j, ∀ b ∈ G j, ∀ x ∈ G a, x ∈ G b → x ≠ j → a = b) :
    (generated G).ncard + 2 ^ ((G j).ncard - 1) ≤
      2 * frequency (generated G) j + 1 := by
  obtain ⟨z,v,w⟩ := wide j p
  have r : PrivateEntries G (G j \ {j}) := by
    intro a t
    obtain ⟨x,m,n⟩ := wide a t.1
    exact ⟨x,m,fun b u y => thin b u.1 a t.1 x y m n⟩
  have d : ∀ a ∈ G j \ {j}, z ∉ G a := fun a t l => t.2 (thin a t.1 j p z l v w)
  have e := h.private_bound p v d r
  rw [Set.sdiff_eq_empty.mpr (show G j \ {j} ⊆ G j from Set.sdiff_subset),
    Set.ncard_empty,pow_zero,Set.ncard_sdiff_singleton_of_mem p] at e
  exact e

#print axioms subunion_mem
#print axioms PrivateEntries.injective
#print axioms SymmetricTable.private_bound
#print axioms SymmetricTable.linear_bound

end GaloisForLFunctions.HTGeometry.Distinctions.Families
