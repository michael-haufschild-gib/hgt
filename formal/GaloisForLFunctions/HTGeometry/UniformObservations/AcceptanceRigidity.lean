import GaloisForLFunctions.HTGeometry.UniformObservations.Mixing
import GaloisForLFunctions.HTGeometry.UniformObservations.ScalarOrder
import GaloisForLFunctions.HTGeometry.UniformObservations.FactorSizes

/-!
# Recovering the complete scalar and ordered law from membership

A positive threshold is tested by scaling the input. The complete
collection of these cuts fixes a real nonnegative value uniquely.
Every complex linear equivalence of the acceptance sets therefore
preserves the metric and the ternary law up to outer reversal.
-/

open Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture

open Intrinsic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An intrinsic prescription for the response on a complex vector
space with a distinguished subset. No real value is supplied. -/
def Reads (S : Set V) (R : V → ℂ) : Prop :=
  ∀ z, (R z).im = 0 ∧ 0 ≤ (R z).re ∧
    ∀ r : ℝ, 0 < r → (gauge r • z ∈ S ↔ (R z).re ≤ r)

theorem Reads.unique {S : Set V} {R T : V → ℂ} (h : Reads S R) (k : Reads S T) : R = T := by
  funext z
  obtain ⟨a,b,c⟩ := h z
  obtain ⟨d,f,g⟩ := k z
  refine Complex.ext ?_ (a.trans d.symm)
  rcases lt_trichotomy (R z).re (T z).re with l|l|l
  · obtain ⟨r,u,v⟩ := exists_between l
    have p := b.trans_lt u
    exact (v.not_ge ((g r p).mp ((c r p).mpr u.le))).elim
  · exact l
  obtain ⟨r,u,v⟩ := exists_between l
  have p := f.trans_lt u
  exact (v.not_ge ((c r p).mp ((g r p).mpr u.le))).elim

theorem Reads.pull {A : Set V} {B : Set W} {R : W → ℂ} (g : Reads B R)
    (e : V ≃ₗ[ℂ] W) (f : ∀ z, e z ∈ B ↔ z ∈ A) : Reads A (fun z => R (e z)) := by
  intro z
  obtain ⟨u,v,w⟩ := g (e z)
  refine ⟨u,v,fun r p => ?_⟩
  rw [← f,e.map_smul,w r p]

theorem Mixes.map {A : Set V} {B : Set W} (h : Mixes A) (e : V ≃ₗ[ℂ] W)
    (f : ∀ z, e z ∈ B ↔ z ∈ A) : Mixes B := by
  intro z w
  obtain ⟨z,rfl⟩ := e.surjective z
  obtain ⟨w,rfl⟩ := e.surjective w
  rw [← e.map_add,← map_sub e,f,f,f]
  exact h _ _

variable {E F : Type*} [Fintype E] [Fintype F] {N : Set (Set E)} {M : Set (Set F)}
    {m : E → E → E} {n : F → F → F}

theorem Mixes.reads (h : Mixes (accepted (returned N))) :
    Reads (accepted (returned N)) (returned N) := by
  obtain ⟨m,k⟩ := h.responds
  exact fun z => ⟨h.real z,reading_nonneg k z,fun r p =>
    gauge_test k.pairs z r p (reading_nonneg k z)⟩

theorem Mixes.recovers (h : Mixes (accepted (returned N))) :
    ∃! R, Reads (accepted (returned N)) R ∧
      ∃! H, FitsMetric R H ∧ ∃! D, FitsEcho R H D :=
  ⟨returned N,⟨h.reads,recover h.real⟩,fun _ p => p.1.unique h.reads⟩

theorem Mixes.sizes [Nonempty E] (h : Mixes (accepted (returned N))) :
    ∃! t : ℕ × ℕ, ∃ R, Reads (accepted (returned N)) R ∧ Sides R t.1 t.2 := by
  obtain ⟨m,k⟩ := h.responds
  obtain ⟨t,p,u⟩ := unique_sizes k
  refine ⟨t,⟨returned N,h.reads,p⟩,?_⟩
  rintro b ⟨R,f,s⟩
  rw [f.unique h.reads] at s
  exact u b s

theorem Mixes.preserves_iff (h : Mixes (accepted (returned N)))
    (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)) :
    (∀ z, e z ∈ accepted (returned M) ↔ z ∈ accepted (returned N)) ↔
      Preserves (returned N) (returned M) e := by
  refine ⟨fun f => ?_,fun g z => ?_⟩
  · have eq := ((h.map e f).reads.pull e f).unique h.reads
    exact fun z => congrFun eq z
  simp only [accepted,Set.mem_setOf_eq,g z]

/-- Membership and vector operations alone constrain the full product.
The equivalence may freely mix all of the original alternatives. -/
theorem equivalence_iff (h : Binary.Responds N m) (k : Binary.Responds M n)
    (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)) :
    (∀ z, e z ∈ accepted (returned M) ↔ z ∈ accepted (returned N)) ↔
    (∀ z w, overlap (e z) (e w) = overlap z w) ∧
    ((∀ A B C, contract n (e A) (e B) (e C) = e (contract m A B C)) ∨
     (∀ A B C, contract n (e A) (e B) (e C) = e (contract m C B A))) :=
  ((closed h).preserves_iff e).trans (symmetry_iff h k e)

#print axioms Reads.unique
#print axioms Mixes.map
#print axioms Mixes.recovers
#print axioms Mixes.sizes
#print axioms Mixes.preserves_iff
#print axioms equivalence_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture
