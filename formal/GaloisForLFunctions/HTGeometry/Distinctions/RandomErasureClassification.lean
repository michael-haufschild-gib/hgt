import GaloisForLFunctions.HTGeometry.Distinctions.ProductDefaults
import GaloisForLFunctions.HTGeometry.Distinctions.NormalizedErasureChart

/-!
# Classification of all consistent positive erasure matrices

The image of a single unit mass under complete erasure is the
unique default distribution. Stability forces it to be a
product supported on the face of possible defaults. Every such
product supplies a consistent family.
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

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem Random.prior (p : Random C F) (s : S ∈ C) :
    let μ := F ∅ (pointMass S 1)
    Prior C μ ∧ Same C F (mix μ) := by
  let μ := F ∅ (pointMass S 1)
  have a := (p.2 ∅).2.1 _ (point_supported s 1) (point_positive S zero_le_one)
  have m : moment μ ∅ = 1 := (a.2.2.sample Set.Subset.rfl).trans (point_empty _ _)
  have e (A) : F A μ = μ := p.1.2 _ _ (Set.empty_subset _) _ (point_supported s 1)
  have k : Same C F (mix μ) := by
    intro A w b
    apply (p.2 A).1.ext (by_matrix _ _) _ b
    intro T t
    rw [(p.2 A).2.row t a.1 a.2.1 m,e]
  refine ⟨⟨a.2.1,m,fun o t A => ?_,factors_iff.mpr fun A => (k A μ a.1).symm.trans (e A)⟩,k⟩
  have d := (p.2 A).2.1 μ a.1 a.2.1
  intro T u
  have v := (p.2 A).2.1 _ (point_supported u 1) (point_positive T zero_le_one)
  have g := (p.2 A).2.exterior a.1 (point_supported u 1) a.2.1
    (point_positive T zero_le_one) (m.trans (point_empty _ _).symm)
  obtain ⟨V,n,r⟩ := d.2.1.partner g (S := o) (by rw [e]; exact t)
  have l : V ∈ C := by_contra fun z => n (v.1 _ z)
  exact patch_eq (v.2.1.concentrated v.2.2 n) r ▸ l

theorem random_iff (s : C.Nonempty) :
    Random C F ↔ ∃! μ, Prior C μ ∧ Same C F (mix μ) := by
  constructor
  · intro p
    obtain ⟨S,t⟩ := s
    refine ⟨_,p.prior t,fun ν b => ?_⟩
    exact (empty_value ν S).symm.trans (b.2 ∅ _ (point_supported t 1)).symm
  rintro ⟨μ,⟨r,k⟩,_⟩
  exact ⟨r.random.1.transport (fun A w a => (k A w a).symm),fun A =>
    (matrix_iff s).mpr ⟨μ,r.noise A,k A⟩⟩

theorem Random.formula (p : Random C F) (s : S ∈ C) (A T : Set I) (a : Supported C w) :
    F A w T = mass (F ∅ (pointMass S 1)) Aᶜ T * mass w A T := by
  rw [(p.prior s).2 A _ a,mix_at]

#print axioms Random.prior
#print axioms random_iff
#print axioms Random.formula

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
