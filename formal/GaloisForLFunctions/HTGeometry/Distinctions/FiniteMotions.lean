import GaloisForLFunctions.HTGeometry.Distinctions.ForestSymmetries
import GaloisForLFunctions.HTGeometry.SymmetricCharacters.PartitionStabilizers

/-!
# Finitely supported motion in the entire family

One fixed off-path block pins the whole partition at that vertex.
For finite support such a block exists along every ray. The infinite
block stabilizer theorem then pins the class of the original point,
even when the family was only required to be preserved as a whole.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

open GaloisForLFunctions.SymmetricCharacters
variable {X : Type*} {W D : Set (Setoid X)} {e : Equiv.Perm X} {s : Setoid X} {A : Set X}

theorem same_block (k : Forest W) (v : Respects W e) (i : s ∈ W)
    (a : Has s A) (m : ∀ x ∈ A, e x = x) : Setoid.comap e s = s := by
  have q : e ⁻¹' A = A := by
    ext x
    change e x ∈ A ↔ x ∈ A
    exact ⟨fun u => e.injective (m (e x) u) ▸ u,fun u => by rwa [m x u]⟩
  exact k.1.eq ((v _).mpr i) i (by rw [← q]; exact a.pre e) a

theorem partition_fixed (k : Forest W) (u : Finitary e) (i : s ∈ W)
    (p : Setoid.comap e s = s) (x : X) : s x (e x) := by
  let f := Quotient.mk s
  have big (y : X) : Set.Infinite {z | f z = f y} := by
    have j := k.infinite_block (show Used W (cell s y) from ⟨s,i,y,rfl⟩)
    exact j.mono (fun _ l => Quotient.sound (s.symm l))
  have t : wordRelation (f ∘ e) = wordRelation f := by
    funext y z
    apply propext
    change Quotient.mk s (e y) = Quotient.mk s (e z) ↔ Quotient.mk s y = Quotient.mk s z
    rw [Quotient.eq,Quotient.eq]
    change Setoid.comap e s y z ↔ _
    rw [p]
  have w := (partition_fixed_iff_of_infinite_blocks f big e u).mp t
  exact Quotient.exact (congrFun w x).symm

theorem gap {G : ℕ → Set X} (h : StrictAnti G) {U : Set X} (m : U.Finite) :
    ∃ n, ∀ z ∈ G n, z ∉ G (n+1) → z ∉ U := by
  by_contra v
  simp only [not_exists,not_forall,not_not] at v
  choose f w using v
  have a {l n : ℕ} (p : l < n) : f l ≠ f n :=
    fun t => (w l).2.1 (t.symm ▸ h.antitone (Nat.succ_le_iff.mpr p) (w n).1)
  have b : Function.Injective f := fun l n t =>
    le_antisymm (le_of_not_gt (fun p => a p t.symm)) (le_of_not_gt (fun p => a p t))
  apply Set.infinite_range_of_injective b
  exact m.subset (by rintro _ ⟨n,rfl⟩; exact (w n).2.2)

namespace Forest
variable (k : Forest W)

theorem off_path (s : W) (x : X) (n : ℕ) :
    ∃ B, Has (k.ray s x (n+1)).val B ∧ B ⊆ k.region s x n \ k.region s x (n+1) := by
  obtain ⟨z,i,j⟩ := Set.not_subset.mp ((k.shrinks s x (Nat.lt_succ_self n)).not_ge)
  let t := k.ray s x (n+1)
  have m : Has t.val (k.region s x n)ᶜ := by
    rw [show t = k.advance x (k.ray s x n) from k.step _ _ _]
    exact (k.advances _ _).2.2.2
  have a : Has t.val (k.region s x (n+1)) := ⟨x,rfl⟩
  refine ⟨cell t.val z,⟨z,rfl⟩,fun y u => ⟨?_,?_⟩⟩
  · by_contra l
    exact ((cell_eq (s := t.val) (x := z) (y := y) u).trans
      (m.cell l) ▸ self t.val z : z ∈ (k.region s x n)ᶜ) i
  intro l
  exact j ((cell_eq (s := t.val) (x := z) (y := y) u).trans (a.cell l) ▸ self t.val z)

include k in
theorem finite_motion (u : Finitary e) : Respects W e ↔ ∀ x, residual W x (e x) := by
  refine ⟨fun v x => residual_iff.mpr fun t i => ?_,respects_of_cells⟩
  let s : W := ⟨t,i⟩
  obtain ⟨n,j⟩ := gap (k.shrinks s x) u
  obtain ⟨B,m,b⟩ := k.off_path s x n
  have w := same_block k v (k.ray s x (n+1)).property m
    (fun z y => by_contra (j z (b y).1 (b y).2))
  have a : e x ∈ k.region s x (n+1) :=
    partition_fixed k u (k.ray s x (n+1)).property w x
  exact (k.shrinks s x).antitone (Nat.zero_le _) a

end Forest

theorem Exact.finite_motion [Nonempty X] (h : Exact D) (u : Finitary e) :
    Respects D e ↔ ∀ x, residual (branching D) x (e x) :=
  h.respects.trans (h.forest.finite_motion u)

#print axioms partition_fixed
#print axioms gap
#print axioms Forest.off_path
#print axioms Forest.finite_motion
#print axioms Exact.finite_motion

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
