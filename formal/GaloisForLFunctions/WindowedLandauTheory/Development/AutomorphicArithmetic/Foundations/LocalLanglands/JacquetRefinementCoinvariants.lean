import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetCoinvariants

/-! Taking Jacquet coinvariants along a refinement kills the same
unipotent differences as taking coarse coinvariants and then the
induced radical inside the Levi. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {k : Type} [Field k] {n m : ℕ} {d : Fin m → ℕ}
  (e : (Σ a : Fin m, Fin (d a)) ≃ Fin n)

local notation "β" => parabolicLabel d e

def refinedLeviRadical (c : Fin n → ℕ) : Subgroup (blockParabolic k β) :=
  ((blockDiagonalGL e).range ⊓ blockUnipotentRadical k (refineBlockLabels β c)).comap
    (blockParabolic k β).subtype

theorem subsingleton_coinvariants_of_jacquet_refinement
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V)
    (c : Fin n → ℕ) (hzero : Subsingleton (JacquetModule (refineBlockLabels β c) ρ)) :
    Subsingleton (Coinvariants ((jacquetAction β ρ).comp (refinedLeviRadical e c).subtype)) := by
  let N := blockUnipotentRadical k (refineBlockLabels β c)
  letI := hzero
  let J := refinedLeviRadical (k := k) e c
  let π := ρ.comp N.subtype
  let σ := jacquetAction β ρ
  let q := jacquetMap β ρ
  let s := Coinvariants.mk (σ.comp J.subtype)
  let f := s.comp q.toLinearMap
  have heq (u : N) : f ∘ₗ π u = f := by
    apply LinearMap.ext
    intro x
    have hp : u.val ∈ blockParabolic k β := fun i j hij =>
      (blockTriangular_of_sub_one (mem_blockUnipotentRadical.mp u.2)) (refineBlockLabels_lt hij)
    let p : blockParabolic k β := ⟨u.val, hp⟩
    let l := blockDiagonalPart e p
    let w := l⁻¹ * p
    have hw : w.val ∈ blockUnipotentRadical k β := blockDiagonalPart_inv_mul_mem_radical e p
    have hl : l ∈ J := ⟨⟨coordinateLeviOver d e p, rfl⟩,
      blockDiagonalPart_mem_radical_of_mem_refinement e c p u.2⟩
    have hpre : q (ρ u.val x) = σ l (q x) := by
      have hmul : p = l * w := (mul_inv_cancel_left l p).symm
      change q (ρ p.val x) = σ l (q x)
      rw [show q (ρ p.val x) = σ p (q x) from LinearMap.congr_fun (q.isIntertwining' p) x,
        hmul, map_mul, Module.End.mul_apply, jacquetAction_eq_one_of_mem_radical β ρ w hw,
        Module.End.one_apply]
    change s (q (ρ u.val x)) = s (q x)
    rw [hpre]
    exact Coinvariants.mk_self_apply (ρ := σ.comp J.subtype) ⟨l, hl⟩ (q x)
  let F := Coinvariants.lift π f heq
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective (σ.comp J.subtype) y
    obtain ⟨x, rfl⟩ := jacquetMap_surjective β ρ z
    exact ⟨Coinvariants.mk π x, Coinvariants.lift_mk π f heq x⟩
  exact hs.subsingleton

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.subsingleton_coinvariants_of_jacquet_refinement
