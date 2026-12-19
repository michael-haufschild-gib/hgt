import GaloisForLFunctions.HilbertMetric.Kernels.ContactResidual
import Mathlib.LinearAlgebra.Lagrange

/-!
# A residual map invisible on small sets

Choose distinct real coordinates for a set of anchors and a set of
other sites. Subtract at the other sites the polynomial of degree
less than the number of anchors interpolating the anchor values.
The kernel of this surjection can realize arbitrary readings on any
set of at most that many sites, including polynomial readings.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact

/-- Arbitrary readings on S have a simultaneous extension in the kernel. -/
def FreeOn (ρ : Test ι κ) (S : Finset ι) :=
  ∀ x : VectorPolys ι, ∃ y, ρ y = 0 ∧ ∀ i ∈ S, y i = x i

theorem free_sites {ρ : Test ι κ} {S : Finset ι} (hs : FreeOn ρ S) (N : ℕ) (L : Family κ) :
    onSites (cover ρ N L) S = onSites (cover ρ N ⊤) S := by
  refine le_antisymm (Submodule.map_mono (mono _ _ le_top)) ?_
  rintro _ ⟨_,⟨p,x,_,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := hs x
  refine ⟨_,⟨p,y,by rw [hy];exact L.zero_mem,rfl⟩,?_⟩
  funext i
  change p + X^N * y i.val = p + X^N * x i.val
  rw [he _ i.property]

theorem all_small {ρ : Test ι κ} {S : Finset ι} (hs : FreeOn ρ S) {U : Family ι}
    (hu : Inside ρ N U) : onSites U S = onSites (cover ρ N ⊤) S := by
  rw [← cover_residual hu]
  exact free_sites hs _ _

variable [Fintype ι] [DecidableEq ι] (z : ι ⊕ κ → ℝ)

def coefficient (i : ι) (j : κ) :=
  eval (z (.inr j)) (Lagrange.basis Finset.univ (fun a => z (.inl a)) i)

def difference : Test (ι ⊕ κ) κ where
  toFun x j := x (.inr j) - ∑ i : ι, x (.inl i) * C (coefficient z i j)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,Finset.mul_sum,mul_assoc]

theorem onto : Function.Surjective (difference z) := by
  intro y
  refine ⟨Sum.elim (fun _ => 0) y,?_⟩
  funext j
  simp [difference]

theorem interpolated (hz : Function.Injective z) {f : ℝ[X]}
    (hf : f.degree < ↑(Fintype.card ι)) :
    difference z (fun i => C (eval (z i) f)) = 0 := by
  have hi : Function.Injective (fun a : ι => z (.inl a)) :=
    fun _ _ e => Sum.inl.inj (hz e)
  rw [← Finset.card_univ] at hf
  have he := Lagrange.eq_interpolate (s := Finset.univ) hi.injOn hf
  funext j
  apply sub_eq_zero.mpr
  have hv := congrArg (eval (z (.inr j))) he
  rw [Lagrange.interpolate_apply,eval_finsetSum] at hv
  simp only [eval_mul,eval_C] at hv
  simpa only [map_sum,map_mul,coefficient] using congrArg C hv

theorem constants [Nonempty ι] (hz : Function.Injective z) : difference z 1 = 0 := by
  have he := interpolated z hz (f := 1) (by rw [degree_one];exact_mod_cast Fintype.card_pos)
  simp only [eval_one,map_one] at he
  exact he

theorem freely [DecidableEq κ] (hz : Function.Injective z) (S : Finset (ι ⊕ κ))
    (hs : S.card ≤ Fintype.card ι) : FreeOn (difference z) S := by
  intro x
  let g (a : ι ⊕ κ) := Lagrange.interpolate S z (Pi.single a 1)
  let y (a i : ι ⊕ κ) := C (eval (z i) (g a))
  have hm (a : ι ⊕ κ) : difference z (y a) = 0 := by
    apply interpolated z hz
    exact (Lagrange.degree_interpolate_lt _ hz.injOn).trans_le (by exact_mod_cast hs)
  refine ⟨∑ a ∈ S, x a • y a,?_,fun i hi => ?_⟩
  · simp only [map_sum,map_smul,hm,smul_zero,Finset.sum_const_zero]
  · rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i hi]
    · simp only [Pi.smul_apply,smul_eq_mul,y,g]
      rw [Lagrange.eval_interpolate_at_node _ hz.injOn hi,Pi.single_eq_same,map_one,mul_one]
    · intro a _ hn
      simp only [Pi.smul_apply,smul_eq_mul,y,g]
      rw [Lagrange.eval_interpolate_at_node _ hz.injOn hi,Pi.single_eq_of_ne hn.symm,map_zero,mul_zero]

omit [DecidableEq ι] in
theorem nodes (ι : Type*) [Fintype ι] : ∃ f : ι → ℝ, Function.Injective f :=
  ⟨fun i => (↑(Fintype.equivFin ι i).val : ℝ),
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)⟩

end Contact

end
end HilbertMetric.PolynomialFrame
