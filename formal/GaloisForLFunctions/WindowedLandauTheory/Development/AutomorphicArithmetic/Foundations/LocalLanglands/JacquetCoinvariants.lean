import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicLevi
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockRadicalNormalizer
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothSubrepresentation

/-! The unnormalized Jacquet representation is the parabolic action on
coinvariants of its unipotent radical. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {k : Type} [Field k] {n : ℕ} (b : Fin n → ℕ)

theorem blockUnipotentRadical_le_blockParabolic :
    blockUnipotentRadical k b ≤ blockParabolic k b :=
  fun _ hg => blockTriangular_of_sub_one hg

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V)

/-- Coinvariants of the radical of the parabolic with block labels `b`. -/
abbrev JacquetModule := Coinvariants (ρ.comp (blockUnipotentRadical k b).subtype)

def jacquetAction : Representation ℂ (blockParabolic k b) (JacquetModule b ρ) :=
  Representation.quotient (ρ.comp (blockParabolic k b).subtype) _
    (fun p _ hv => blockTriangular_apply_mem_blockCoinvariantKer ρ p.2 hv)

def jacquetMap : IntertwiningMap (ρ.comp (blockParabolic k b).subtype) (jacquetAction b ρ) :=
  ⟨Coinvariants.mk _, fun _ => LinearMap.ext fun _ => rfl⟩

theorem jacquetMap_surjective : Function.Surjective (jacquetMap b ρ) :=
  Coinvariants.mk_surjective (ρ.comp (blockUnipotentRadical k b).subtype)

theorem jacquetAction_eq_one_of_mem_radical (u : blockParabolic k b)
    (hu : u.val ∈ blockUnipotentRadical k b) :
    jacquetAction b ρ u = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := jacquetMap_surjective b ρ z
  exact Coinvariants.mk_self_apply (ρ := ρ.comp (blockUnipotentRadical k b).subtype) ⟨u.val, hu⟩ v

variable [TopologicalSpace k] [IsTopologicalRing k]

theorem isSmooth_jacquetAction (hρ : ∀ v : V, IsOpen {g : GL (Fin n) k | ρ g v = v}) :
    ∀ z : JacquetModule b ρ, IsOpen {u : blockParabolic k b | jacquetAction b ρ u z = z} := by
  intro z
  obtain ⟨v, rfl⟩ := jacquetMap_surjective b ρ z
  refine (jacquetAction b ρ).isOpen_vectorStabilizer_of_open_subgroup
    (H := (ρ.vectorStabilizer v).comap (blockParabolic k b).subtype)
    ((hρ v).preimage continuous_subtype_val) ?_
  intro u hu
  change Coinvariants.mk _ (ρ u.val v) = Coinvariants.mk _ v
  exact congrArg (Coinvariants.mk (ρ.comp (blockUnipotentRadical k b).subtype))
    ((ρ.mem_vectorStabilizer v u.val).mp hu)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isSmooth_jacquetAction
#print axioms GlobalTheory.GLp.jacquetAction_eq_one_of_mem_radical
