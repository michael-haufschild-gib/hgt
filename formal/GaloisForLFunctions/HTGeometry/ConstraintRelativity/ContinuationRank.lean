import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Which finite quotients retain a discrepancy?

On a possibly infinite vector space of discrepancies, fix the linear operations.
A quotient allows these operations exactly when its kernel is invariant.
The least dimension needed to distinguish a marked vector from zero can
be read off from scalar observations after arbitrary strings of operations.
-/

namespace HTGeometry.ConstraintRelativity.Continuation

open Module
noncomputable section
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The empty string tests the vector itself. -/
def act (T : ι → V →ₗ[k] V) : List ι → V →ₗ[k] V
  | [] => LinearMap.id
  | i :: w => (act T w).comp (T i)

/-- For a fixed scalar readout, collect all its continuations. -/
def responses (T : ι → V →ₗ[k] V) (f : V →ₗ[k] k) : V →ₗ[k] (List ι → k) where
  toFun x w := f (act T w x)
  map_add' x y := by funext w; simp
  map_smul' c x := by funext w; simp

/-- A quotient by N carries the action of every letter. -/
def Stable (T : ι → V →ₗ[k] V) (N : Submodule k V) : Prop :=
  ∀ i, ∀ x ∈ N, T i x ∈ N

theorem stable_ker (T : ι → V →ₗ[k] V) (f : V →ₗ[k] k) :
    Stable T (LinearMap.ker (responses T f)) := by
  intro i x hx
  rw [LinearMap.mem_ker] at hx ⊢
  funext w
  exact congrFun hx (i :: w)

theorem stable_ker_maximal {T : ι → V →ₗ[k] V} {N : Submodule k V}
    (hN : Stable T N) {f : V →ₗ[k] k} (hf : N ≤ LinearMap.ker f) :
    N ≤ LinearMap.ker (responses T f) := by
  intro x hx
  rw [LinearMap.mem_ker]
  funext w
  change f (act T w x) = 0
  apply LinearMap.mem_ker.mp
  apply hf
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih => exact ih (hN i x hx)

/-- The admissible kernels are invariant and must kill U. For a restricted
experiment U may contain all variations on sites outside the experiment. -/
def retains (T : ι → V →ₗ[k] V) (U : Submodule k V) (b : V) (n : ℕ) : Prop :=
  ∃ N : Submodule k V, U ≤ N ∧ Stable T N ∧ b ∉ N ∧
    FiniteDimensional k (V ⧸ N) ∧ finrank k (V ⧸ N) ≤ n

/-- For a fixed detector it is unnecessary to optimize over stable kernels.
The kernel of all continuations is the largest possible one. -/
theorem rank_le_quotient {T : ι → V →ₗ[k] V}
    {N : Submodule k V} [FiniteDimensional k (V ⧸ N)] (hN : Stable T N)
    {f : V →ₗ[k] k} (hf : N ≤ LinearMap.ker f) :
    FiniteDimensional k (LinearMap.range (responses T f)) ∧
    finrank k (LinearMap.range (responses T f)) ≤ finrank k (V ⧸ N) := by
  have h := stable_ker_maximal hN hf
  haveI := Module.Finite.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)
  have e := (responses T f).quotKerEquivRange
  refine ⟨e.finiteDimensional,?_⟩
  rw [← e.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective h)

/-- The detector is chosen along with the scalar readout. Every admissible
continuation of U must remain invisible to that readout. -/
theorem retains_iff_rank (T : ι → V →ₗ[k] V)
    (U : Submodule k V) (b : V) (n : ℕ) :
    retains T U b n ↔ ∃ f : V →ₗ[k] k,
      U ≤ LinearMap.ker (responses T f) ∧ f b ≠ 0 ∧
      FiniteDimensional k (LinearMap.range (responses T f)) ∧
      finrank k (LinearMap.range (responses T f)) ≤ n := by
  constructor
  · rintro ⟨N,hU,hN,hb,hfin,hn⟩
    have hq : N.mkQ b ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact hb
    obtain ⟨g,hg⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k (N.mkQ b)).mp hq)
    have hz : N ≤ LinearMap.ker (g.comp N.mkQ) := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
    have hle := stable_ker_maximal hN hz
    obtain ⟨hp,hr⟩ := rank_le_quotient hN hz
    exact ⟨g.comp N.mkQ,hU.trans hle,hg,hp,hr.trans hn⟩
  · rintro ⟨f,hU,hf,hfin,hn⟩
    refine ⟨_,hU,stable_ker T f,?_,?_,?_⟩
    · intro hb
      exact hf (congrFun (LinearMap.mem_ker.mp hb) [])
    · exact (responses T f).quotKerEquivRange.symm.finiteDimensional
    · rw [(responses T f).quotKerEquivRange.finrank_eq]
      exact hn

/-- Allowing more continuations may increase the required dimension. -/
theorem retains_restrict {κ : Type*} (T : ι → V →ₗ[k] V) (U : Submodule k V)
    (b : V) (n : ℕ) (g : κ → ι) :
    retains T U b n → retains (T ∘ g) U b n := by
  rintro ⟨N,hU,hN,hb,hfin,hn⟩
  exact ⟨N,hU,fun i => hN (g i),hb,hfin,hn⟩

end
end HTGeometry.ConstraintRelativity.Continuation
