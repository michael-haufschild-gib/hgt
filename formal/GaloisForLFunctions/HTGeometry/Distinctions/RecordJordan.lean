import GaloisForLFunctions.HTGeometry.Distinctions.RecordGeometry
import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeCone

/-!
# From the first collisions to tensors and the Jordan identity

Attach a complex amplitude to each available position. Preserving the
product on the two minimal readings of each critical union detects
the simple tensors. Under the analytic, locality, sign and calibration
conditions of the shared response problem the associated response is
unique and its polarization satisfies the Jordan triple identity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

open UniformObservations.Exclusion UniformObservations.Exclusion.Shared
open UniformObservations.Exclusion.Quadratic

variable {X E : Type*} {U : Set E → Set X} {N : Set (Set E)}

def contents (a : Sym2 E) := {x | x ∈ a}

theorem contents_pair (x y : E) : contents s(x,y) = {x,y} := by
  ext t
  rw [contents,Set.mem_setOf_eq,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff]

theorem contents_injective : Function.Injective (contents (E := E)) :=
  fun _ _ h => Sym2.ext fun x => Set.ext_iff.mp h x

/-- Conservation of the product under exchanging two minimal readings. -/
def Stable (U : Set E → Set X) (x : E → ℂ) : Prop :=
  ∀ a b, swapLoss U (contents a) (contents b) → square x a = square x b

namespace Geometry
variable (g : Geometry U N)

include g in
theorem moved (r : Replaces N) (a b : Sym2 E) :
    swapLoss U (contents a) (contents b) ↔ a ≠ b ∧ r.exchange a = b := by
  rw [g.2.2.choose_spec]
  constructor
  · rintro ⟨i,j,q,n,w⟩
    have e := contents_injective (q.trans (contents_pair _ _).symm)
    have f : r.exchange s(i,j) = b := (contents_injective w).symm
    exact ⟨fun v => n ((r.fixed i j).mp (f.trans (v.symm.trans e))),e.symm ▸ f⟩
  rintro ⟨n,rfl⟩
  induction a using Sym2.ind with
  | _ i j =>
    exact ⟨i,j,contents_pair i j,fun k => n ((r.fixed i j).mpr k).symm,rfl⟩

include g in
theorem stable (r : Replaces N) (x : E → ℂ) : Stable U x ↔ Simple r x := by
  constructor
  · intro w
    funext a
    change square x (r.exchange a) = square x a
    by_cases k : a = r.exchange a
    · exact congrArg (square x) k.symm
    exact (w _ _ ((g.moved r _ _).mpr ⟨k,rfl⟩)).symm
  intro w a b p
  have e := (g.moved r a b).mp p
  rw [← e.2]
  exact (congrFun w a).symm

variable [Fintype E]
include g in
theorem tensor {m : E → E → E} (h : Binary.Responds N m) (x : E → ℂ) :
    Stable U x ↔ ∃ u v, h.matrix x = criticalHorizonSegreTensor u v :=
  (g.stable g.2.2.choose x).trans (simple_tensor _ h x)

include g in
theorem response : ∃! q, Rule N q ∧ Fundamental q ∧ Jordan (polarize q) ∧
    diagonalOf (polarize q) = q ∧ ∀ x, Stable U x ↔ Line q x := by
  obtain ⟨q,h,_⟩ := (selection N).mp g.2.2.choose
  exact ⟨q,⟨h,h.algebra.1,h.algebra.2.1,h.algebra.2.2,
    fun x => (g.stable h.replaces x).trans (h.pure h.replaces x)⟩,fun _ i => i.1.unique h⟩

end Geometry

theorem Optimal.response {C : Set (Set E)} [Finite E] {r : Set E}
    [Fintype (addresses C r)] (o : Optimal C) (i : r ∈ C) (v : r.Nonempty) :
    ∃! q, Rule (alternatives (observation C r)) q ∧ Fundamental q ∧
      Jordan (polarize q) ∧ diagonalOf (polarize q) = q ∧
      ∀ x, Stable (observation C r) x ↔ Line q x :=
  (o.geometry i v).response

#print axioms Geometry.moved
#print axioms Geometry.stable
#print axioms Geometry.tensor
#print axioms Geometry.response
#print axioms Optimal.response

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
