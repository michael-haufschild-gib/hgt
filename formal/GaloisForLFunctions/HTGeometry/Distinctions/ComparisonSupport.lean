import GaloisForLFunctions.HTGeometry.Distinctions.ComparisonClosure

/-!
# The finite support of an additive comparison

Query an output comparison only on the singleton cuts. For a finite
source the resulting support is even and gives the exact parity
formula on every question. Support at most two is necessary and
sufficient for extending the map to arbitrary observations.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

open Maps
variable {X Y : Type*} {T : Bit Y →+ Bit X}

def support (T : Bit Y →+ Bit X) (x y : X) : Set Y := kept (accepts T x y)

theorem support_at (T : Bit Y →+ Bit X) (x y : X) (a : Y) :
    a ∈ support T x y ↔ ¬(T (cut {a})).obs x y := Iff.rfl

theorem Geometric.short (g : Geometric T) (x y : X) : Short (support T x y) := by
  rcases g x y with k|⟨a,b,u⟩
  · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun _ t => t (k _))
  have w : support T x y = toggle {a} {b} := by
    ext i
    rw [support_at,u,mem_toggle]
    change (¬questionOf {i} a b) ↔ _
    rw [asks]
    simp only [Set.mem_singleton_iff,eq_comm (a := i)]
  rw [w]; exact Short.sum _ _

theorem finite_formula (T : Bit Y →+ Bit X) (x y : X) {S : Set Y} (u : S.Finite) :
    (T (cut S)).obs x y ↔ Even (support T x y ∩ S).ncard :=
  (accepts_character T x y).finite_diff u

theorem from_short (T : Bit Y →+ Bit X) (x y : X) {S : Set Y} (u : S.Finite)
    (k : Short (support T x y)) :
    (T (cut S)).obs x y ↔ Together (questionOf S) (support T x y) := by
  rw [finite_formula T x y u,Set.inter_comm,k.parity]

theorem even_support [Finite Y] (T : Bit Y →+ Bit X) (x y : X) :
    Even (support T x y).ncard := by
  have i := (finite_formula T x y (Set.toFinite Set.univ)).mp (accepts_all _ _ _)
  rwa [Set.inter_univ] at i

theorem geometric_finite [Finite Y] :
    Geometric T ↔ ∀ x y, (support T x y).ncard ≤ 2 := by
  refine ⟨fun h x y => (h.short x y).bound,fun m x y => ?_⟩
  have l := m x y
  have t : Short (support T x y) := by
    obtain ⟨n,h⟩ := even_support T x y
    have w : (support T x y).ncard = 0 ∨ (support T x y).ncard = 2 := by omega
    exact w.imp (Set.ncard_eq_zero (Set.toFinite _)).mp Set.ncard_eq_two.mp
  have k (p : Bit Y) : (T p).obs x y ↔ Together p.obs (support T x y) := by
    obtain ⟨S,rfl⟩ := p.covers
    exact from_short _ _ _ (Set.toFinite S) t
  rcases t with e|⟨a,b,_,e⟩
  · exact .inl fun p => (k p).mpr (by rw [e]; exact together_empty _)
  exact .inr ⟨a,b,fun p => by rw [k,e,together_pair]⟩

theorem all_three [Finite Y] (h : Nat.card Y ≤ 3) (T : Bit Y →+ Bit X) :
    ∃! F, Extends T F := by
  rw [extension_iff,geometric_finite]
  intro x y
  have a := Set.ncard_le_ncard (Set.subset_univ (support T x y))
  rw [Set.ncard_univ] at a
  obtain ⟨_,k⟩ := even_support T x y
  omega

#print axioms Geometric.short
#print axioms finite_formula
#print axioms even_support
#print axioms geometric_finite
#print axioms all_three

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
