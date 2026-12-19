import GaloisForLFunctions.HilbertMetric.Kernels.OrthogonalResidual
import GaloisForLFunctions.HilbertMetric.Kernels.ContactTransitions

/-!
# Every directed distance in a fixed observation fibre

On k+n sites all projections to at most k labels can agree while the
distances between n admissible laws are prescribed arbitrarily, subject
only to the directed triangle axioms. One orthogonal projection works
for every distance table. The associated transitions realize the full
common-basis mirror product, including the singular limit.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

namespace Box

theorem absorbs (d e : ι → ℕ) (m : ℕ) :
    Absorbs (family d) (family e) m ↔ ∀ i, d i ≤ m + e i := by
  constructor
  · intro h i
    apply powers_le
    rw [pow_add]
    exact h _ (powers e) i
  · intro h x hx i
    refine dvd_trans (pow_dvd_pow _ (h i)) ?_
    rw [pow_add]
    obtain ⟨y,hy⟩ := hx i
    exact ⟨y,by rw [Pi.smul_apply,smul_eq_mul,hy,mul_assoc]⟩

theorem realized {d : ι → ι → ℕ} (hd : Directed d) (hn : ∀ i j, d i j ≤ N) :
    lags (fun i => family (d i)) = d := by
  funext i j
  apply le_antisymm
  · exact lag_le ((absorbs _ _ _).mpr (hd.2 i j))
  · have he := (absorbs _ _ _).mp (absorbs_lag (depth (hn i)) (family (d j))) j
    rw [hd.1 j,add_zero] at he
    exact he

end Box

namespace Contact

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem tables [Nonempty ι] :
    ∃ R : Matrix κ (ι ⊕ κ) ℝ, R * Rᵀ = 1 ∧ ∀ N : ℕ, ∀ d : κ → κ → ℕ, Directed d →
      (∀ i j, d i j ≤ N) → ∃ A : κ → Family (ι ⊕ κ), lags A = d ∧
        (∀ i, Inside (test R) N (A i) ∧ AlgebraMetric (metric (2*N) (A i)) ∧
         (∀ S : Finset (ι ⊕ κ), S.card ≤ Fintype.card ι →
          onSites (A i) S = onSites (upper (test R) N) S) ∧
         push R (metric (2*N) (A i)) = (X:ℝ[X])^(2*N) • weights (d i)) := by
  obtain ⟨R,hr,hz,hf⟩ := orthogonal ι κ
  refine ⟨R,hr,fun N d hd hn =>
    ⟨fun i => cover (test R) N (Box.family (d i)),?_,fun i => ?_⟩⟩
  · exact (funext fun i => funext fun j =>
      isometry hz (test_onto hr) N (Box.family (d i)) (Box.family (d j))).trans
      (Box.realized hd hn)
  · have hi := Box.depth (hn i)
    refine ⟨inside _ hi,law _ hi,fun S hs => free_sites (hf S hs) _ _,?_⟩
    rw [compressed_metric hr hz,Box.diagonal_metric (hn i)]

theorem hidden_product (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : κ → κ → ℕ) (hd : Directed d) :
    ∃ N : ℕ, ∃ A : κ → Family (ι ⊕ κ), ∃ h : ∀ i, Depth (2*N) (A i),
      lags A = d ∧
      (∀ i, AlgebraMetric (metric (2*N) (A i))) ∧
      (∀ i j (S : Finset (ι ⊕ κ)), S.card ≤ Fintype.card ι →
        onSites (A i) S = onSites (A j) S) ∧
      ∀ t : ℝ, Function.Injective (Blocks.represent h t) ∧ Blocks.represent h t 1 = 1 ∧
        ∀ B D, Blocks.represent h t (compose d t B D) =
          Blocks.represent h t B * Blocks.represent h t D := by
  let N := Finset.univ.sup (fun p : κ × κ => d p.1 p.2)
  have hn (i j : κ) : d i j ≤ N :=
    Finset.le_sup (f := fun p : κ × κ => d p.1 p.2) (Finset.mem_univ (i,j))
  obtain ⟨R,_,hr⟩ := tables (ι := ι) (κ := κ)
  obtain ⟨A,he,ha⟩ := hr N d hd hn
  let h : ∀ i, Depth (2*N) (A i) := fun i => (ha i).1.1
  have hu : ∀ i, (1:VectorPolys (ι ⊕ κ)) ∈ A i :=
    fun i => ((algebra_metric (h i)).mp (ha i).2.1).1
  refine ⟨N,A,h,he,fun i => (ha i).2.1,fun i j S hs =>
    ((ha i).2.2.1 S hs).trans ((ha j).2.2.1 S hs).symm,
    fun t => ⟨Blocks.faithful h hu t,Blocks.unit h t,?_⟩⟩
  rw [← he]
  exact Blocks.multiplication h t

end Contact

end
end HilbertMetric.PolynomialFrame
