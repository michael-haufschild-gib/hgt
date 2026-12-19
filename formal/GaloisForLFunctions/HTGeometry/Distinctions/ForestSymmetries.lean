import GaloisForLFunctions.HTGeometry.Distinctions.ForestComponents

/-!
# The symmetries of a family with unique blocks

The branching partitions control the entire symmetry group. A
permutation preserving all of their individual classes automatically
preserves every observation in the family up to reindexing.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

variable {X : Type*} {D W : Set (Setoid X)} {r : Setoid X} {e : Equiv.Perm X} {A : Set X}

def Respects (D : Set (Setoid X)) (e : Equiv.Perm X) :=
  ∀ s, Setoid.comap e s ∈ D ↔ s ∈ D

def Finitary (e : Equiv.Perm X) := Set.Finite {x | e x ≠ x}

theorem unmap (e : Equiv.Perm X) (s : Setoid X) :
    Setoid.comap e.symm (Setoid.comap e s) = s := by
  apply Setoid.ext
  intro x y
  change s (e (e.symm x)) (e (e.symm y)) ↔ _
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem Respects.symm (h : Respects D e) : Respects D e.symm := by
  intro s
  have t := h (Setoid.comap e.symm s)
  rw [show Setoid.comap e (Setoid.comap e.symm s) = s from unmap e.symm _] at t
  exact t.symm

theorem narrow_pre (e : Equiv.Perm X) (r : Setoid X) :
    Narrow (Setoid.comap e r) ↔ Narrow r := by
  refine ⟨fun i => ?_,(Maps.pullback e).2 r⟩
  rw [← unmap e r]
  exact (Maps.pullback e.symm).2 _ i

theorem Respects.branches (h : Respects D e) : Respects (branching D) e :=
  fun s => and_congr (h s) (not_congr (narrow_pre e s))

theorem cell_pre (e : Equiv.Perm X) (s : Setoid X) (x : X) :
    cell (Setoid.comap e s) x = e ⁻¹' cell s (e x) := rfl

theorem Has.pre (h : Has r A) (e : Equiv.Perm X) : Has (Setoid.comap e r) (e ⁻¹' A) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨e.symm x,by rw [cell_pre,e.apply_symm_apply]⟩

theorem Respects.used (h : Respects W e) (u : Used W A) : Used W (e ⁻¹' A) := by
  obtain ⟨s,i,k⟩ := u
  exact ⟨_,(h _).mpr i,k.pre e⟩

theorem Respects.used_iff (h : Respects W e) (A : Set X) : Used W (e ⁻¹' A) ↔ Used W A := by
  refine ⟨fun i => ?_,h.used⟩
  have m := h.symm.used i
  have w : e.symm ⁻¹' (e ⁻¹' A) = A := Set.ext fun x => by
    change e (e.symm x) ∈ A ↔ _
    rw [e.apply_symm_apply]
  rwa [w] at m

theorem Respects.complete (h : Respects W e) : Respects (fill W) e := by
  intro s
  apply or_congr (h s)
  apply and_congr (narrow_pre e s)
  constructor
  · intro v x t
    have z := v (e.symm x)
    rw [cell_pre,e.apply_symm_apply,h.used_iff] at z
    exact z t
  intro v x
  rw [cell_pre,h.used_iff]
  exact v _

theorem Exact.respects [Nonempty X] (h : Exact D) :
    Respects D e ↔ Respects (branching D) e := by
  refine ⟨Respects.branches,fun k => ?_⟩
  exact h.recover ▸ k.complete

/-- Agreement on every branching observation. -/
@[implicit_reducible] def residual (W : Set (Setoid X)) := sInf W

theorem residual_iff {x y : X} : residual W x y ↔ ∀ s ∈ W, s x y := Setoid.sInf_iff

theorem cellwise (i : ∀ x, residual W x (e x)) (j : r ∈ W) : Setoid.comap e r = r := by
  have t (x) := residual_iff.mp (i x) _ j
  exact Setoid.ext fun x y => ⟨fun v => r.trans (t x) (r.trans v (r.symm (t y))),
    fun v => r.trans (r.symm (t x)) (r.trans v (t y))⟩

theorem respects_of_cells (i : ∀ x, residual W x (e x)) : Respects W e := by
  intro r
  refine ⟨fun v => ?_,fun v => (cellwise i v).symm ▸ v⟩
  have j (x) : residual W x (e.symm x) := by
    have t := i (e.symm x)
    rw [e.apply_symm_apply] at t
    exact (residual W).symm t
  have k := cellwise j v
  rw [unmap] at k
  exact k.symm ▸ v

theorem Forest.all_levels (k : Forest W) (x y : X) :
    residual W x y ↔ ∀ (s : W) (n : ℕ), y ∈ k.region s x n := by
  rw [residual_iff]
  exact ⟨fun f s n => f _ (k.ray s x n).property,fun f s i => f ⟨s,i⟩ 0⟩

#print axioms Respects.complete
#print axioms Exact.respects
#print axioms residual_iff
#print axioms cellwise
#print axioms respects_of_cells
#print axioms Forest.all_levels

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
