import GaloisForLFunctions.HilbertMetric.Kernels.IndependentOrders

/-!
# All polynomial families inside a single observation fibre

For k positive, m free coordinates and depth N, use k+m sites at
precision 2N. The resulting interval of unital algebras has the order
of all depth-N families on m labels. On any k sites every point has
the full image allowed by order-N contact. The number of sites is
minimal, even if only one k-site projection is fixed in advance.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact
open Omission
variable [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Even the independent delays force at least one omitted site per
coordinate. The lower bound needs no algebra operations. -/
theorem required (hN : 0 < N) (F : Family κ → Family ι) {S : Finset ι}
    (hs : S.Nonempty)
    (h : ∀ L, Depth N L → Depth (2*N) (F L))
    (hc : ∀ L, Depth N L → Congruent N (F L))
    (hp : ∀ L H, Depth N L → Depth N H → onSites (F L) S = onSites (F H) S)
    (hm : ∀ L H, Depth N L → Depth N H → L < H → F L < F H) :
    S.card + Fintype.card κ ≤ Fintype.card ι := by
  have h0 : Depth N (Box.family (0:κ → ℕ)) := Box.depth (fun _ => Nat.zero_le _)
  have hn : Depth N (Box.family (fun _ : κ => N)) := Box.depth (fun _ => le_rfl)
  have upperBound := width_bound (h _ hn) (h _ h0) (hc _ h0) hs (hp _ _ hn h0)
  have lowerBound := Box.span (N := N) (fun d => loss (F (Box.family d))) (by
    intro d e he hde
    have hd := Box.depth (fun i => (hde.le i).trans (he i))
    have hu := Box.depth he
    exact loss_strict (h _ hu) (h _ hd) (hm _ _ hu hd (Box.strict hde)))
  have he := Nat.le_of_mul_le_mul_right
    (Nat.le_of_add_le_add_left (lowerBound.trans upperBound)) hN
  have := S.card_le_univ
  omega

/-- The residual can be chosen once for all depths and all families. -/
theorem universal (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty ι] :
    ∃ ρ : Test (ι ⊕ κ) κ, ρ 1 = 0 ∧ Function.Surjective ρ ∧
      ∀ S : Finset (ι ⊕ κ), S.card ≤ Fintype.card ι → FreeOn ρ S := by
  classical
  obtain ⟨z,hz⟩ := nodes (ι ⊕ κ)
  exact ⟨difference z,constants _ hz,Contact.onto _,freely _ hz⟩

theorem interval [DecidableEq κ] [Nonempty ι] (N : ℕ) :
    ∃ ρ : Test (ι ⊕ κ) κ,
      (∀ U, Inside ρ N U ↔ ∃! L : Family κ, Depth N L ∧ cover ρ N L = U) ∧
      (∀ L H, cover ρ N L ≤ cover ρ N H ↔ L ≤ H) ∧
      (∀ U, Inside ρ N U → AlgebraMetric (metric (2*N) U) ∧
        (∀ S : Finset (ι ⊕ κ), S.card ≤ Fintype.card ι → onSites U S = onSites (upper ρ N) S)) ∧
      loss (cover ρ N (bottom κ N)) = loss (upper ρ N) + Fintype.card κ * N := by
  obtain ⟨ρ,hz,ho,hf⟩ := universal ι κ
  exact ⟨ρ,classify hz ho,reflect hz ho N,
    fun _ h => ⟨inside_algebra ho h,fun S hs => all_small (hf S hs) h⟩,width hz ho N⟩

end Contact

end
end HilbertMetric.PolynomialFrame
