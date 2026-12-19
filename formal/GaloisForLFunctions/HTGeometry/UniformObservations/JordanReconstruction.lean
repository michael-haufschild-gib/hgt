import GaloisForLFunctions.HTGeometry.UniformObservations.JordanTriple

/-!
# The object reconstructed by midpoint closure

The acceptance set and the Jordan triple system determine each other,
including their complex linear isomorphisms. The ordered matrix product
is recoverable only up to a simultaneous exchange of the outer inputs.
The quadratic form of the Jordan law does not require this choice.
-/

open Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Mixture Intrinsic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem Jordan.pull {T : V → V → V → V} {S : W → W → W → W}
    (k : Jordan S) (e : V ≃ₗ[ℂ] W) (t : ∀ x y z, e (T x y z) = S (e x) (e y) (e z)) :
    Jordan T := by
  constructor
  · intro x y z
    apply e.injective
    rw [t,t,k.swap]
  · intro a b c d
    apply e.injective
    simp only [t,e.map_add,k.addL]
  · intro a b c d
    apply e.injective
    simp only [t,e.map_add,k.addM]
  · intro r x y z
    apply e.injective
    simp only [t,e.map_smul,k.scaleL]
  · intro r x y z
    apply e.injective
    simp only [t,e.map_smul,k.scaleM]
  intro a b x y z
  apply e.injective
  simp only [t,e.map_add]
  exact k.identity _ _ _ _ _

theorem polar_map {q : V → V → V} {r : W → W → W} (e : V ≃ₗ[ℂ] W)
    (t : ∀ x y, e (q x y) = r (e x) (e y)) (x y z : V) :
    e (polarize q x y z) = polarize r (e x) (e y) (e z) := by
  simp only [polarize,e.map_smul,map_sub e,t,e.map_add]

theorem pairing_pull {q : V → V → V} {r : W → W → W} {H : W → W → ℂ}
    (p : Pairing r H) (e : V ≃ₗ[ℂ] W) (t : ∀ x y, e (q x y) = r (e x) (e y)) :
    Pairing q (fun x y => H (e x) (e y)) := by
  refine ⟨fun x y z => by simp only [e.map_add,p.1],fun x l y => ?_⟩
  have v : Line r (e x) := by
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    obtain ⟨a,u⟩ := l z
    exact ⟨a,by rw [← t,u,e.map_smul]⟩
  apply e.injective
  rw [t,e.map_smul,p.2 _ v]

variable {E F : Type*} [Fintype E] [Fintype F] {N : Set (Set E)} {M : Set (Set F)}
    {m : E → E → E}

theorem standard_map (h : Binary.Responds N m) (x y z : E → ℂ) :
    encoding h (polarize (Q N) x y z) =
      standardProduct (encoding h x) (encoding h y) (encoding h z) := by
  have t (a b : E → ℂ) : encoding h (Q N a b) =
      diagonalOf standardProduct (encoding h a) (encoding h b) := by
    rw [diagonalOf,standard_diagonal]
    exact representation h a b
  have k := polar_map (encoding h) t x y z
  rw [standard_jordan.recover] at k
  exact k

theorem system (f : Fundamental (Q N)) :
    Jordan (polarize (Q N)) ∧ diagonalOf (polarize (Q N)) = Q N := by
  obtain ⟨_,h⟩ := (fundamental_iff _).mp f
  refine ⟨standard_jordan.pull (encoding h) (standard_map h),?_⟩
  funext x y
  apply (encoding h).injective
  rw [diagonalOf,standard_map,standard_diagonal]
  exact (representation h x y).symm

/-- Neither bilinearity of the untyped signal in its repeated input
nor the Jordan identity is a premise of the geometric test. -/
theorem system_iff (N : Set (Set E)) :
    Mixes (accepted (returned N)) ↔ ∃! T, Jordan T ∧ diagonalOf T = Q N := by
  rw [geometry_iff]
  constructor
  · intro p
    refine ⟨_,system p,fun T t => ?_⟩
    rw [← t.2,t.1.recover]
  rintro ⟨T,⟨h,e⟩,_⟩
  rw [← e]
  exact h.fundamental

/-- Only vector operations and membership occur in the prescription
for the unique product on the right. -/
theorem from_set (g : Mixes (accepted (returned N))) :
    ∃! T, Jordan T ∧ Recovers (accepted (returned N)) (diagonalOf T) := by
  simp only [recovers_iff g]
  exact (system_iff _).mp g

theorem from_product (g : Mixes (accepted (returned N))) :
    ∃! B, Measures (diagonalOf (polarize (Q N))) B := by
  have f := (geometry_iff N).mp g
  rw [(system f).2]
  exact (mutual_recovery f).2.1

/-- Intertwining Q alone implies isometry. -/
theorem q_isometry (p : Activation.Pairs N) (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ))
    (t : ∀ x y, e (Q N x y) = Q M (e x) (e y)) (x y : E → ℂ) :
    overlap (e x) (e y) = overlap x y := by
  have u := (pairing_iff p).mp (pairing_pull (pairs M) e t)
  exact congrFun (congrFun u x) y

theorem q_maps (g : Mixes (accepted (returned N))) (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)) :
    (∀ x, e x ∈ accepted (returned M) ↔ x ∈ accepted (returned N)) ↔
    (∀ x y, e (Q N x y) = Q M (e x) (e y)) := by
  constructor
  · intro s
    obtain ⟨_,h⟩ := g.responds
    obtain ⟨_,k⟩ := (g.map e s).responds
    have u := ((Mixture.equivalence_iff h k e).mp s).2
    intro x y
    rw [matrix_rule h,matrix_rule k]
    exact (u.elim (fun v => v x y x) (fun v => v x y x)).symm
  intro t
  apply (g.preserves_iff e).mpr
  intro x
  change overlap (Q M (e x) (e x)) (e x) = overlap (Q N x x) x
  rw [← t,q_isometry ((Reality.reality_iff N).mp g.real) e t]

theorem isomorphisms (g : Mixes (accepted (returned N))) (k : Mixes (accepted (returned M)))
    (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)) :
    (∀ x, e x ∈ accepted (returned M) ↔ x ∈ accepted (returned N)) ↔
      ∀ x y z, e (polarize (Q N) x y z) = polarize (Q M) (e x) (e y) (e z) := by
  rw [q_maps g e]
  refine ⟨polar_map e,fun t x y => ?_⟩
  have a := (system ((geometry_iff _).mp g)).2
  have b := (system ((geometry_iff _).mp k)).2
  exact (congrArg e (congrFun (congrFun a x) y).symm).trans
    ((t x y x).trans (congrFun (congrFun b (e x)) (e y)))

#print axioms standard_map
#print axioms system
#print axioms system_iff
#print axioms from_set
#print axioms from_product
#print axioms q_isometry
#print axioms q_maps
#print axioms isomorphisms

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
