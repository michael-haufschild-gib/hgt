import GaloisForLFunctions.HTGeometry.Distinctions.ExchangesInsideMaps

/-!
# Reversibility of the first changes on the least family

An arbitrary allowed map may be irreversible. Minimality of
its moved set forces its transpose to be a single exchange,
and therefore the original map is also an involution.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Bases

open Loss Elementary Incidence Incidence.Changes
open Incidence.Unions
open Incidence.Unions.Atoms (inclusion points)

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
  {x y : B} {i j : Item B} {p q r : Point B} {σ τ : Item B → Item B}
  {α : Item B → Item C} {f : Point C → Point B} {g : Point B → Point B}

theorem fixes_atom (h : Ample B) (k : Transposes σ g)
    (l : σ (missing h r.property) = missing h r.property) : g r = r := by
  by_contra a
  have s := (k _ r).mpr ((at_missing h).mpr a)
  rw [l] at s
  exact (at_missing (p := r) (q := r) h).mp s rfl

theorem outside_fixed (h : Ample B) (k : Transposes σ g)
    (a : ∀ i : Item B, (p.val ≤ i.val ↔ (g p).val ≤ i.val) → σ i = i)
    (b : r ≠ p) (c : r ≠ g p) : g r = r :=
  fixes_atom h k (a _ (iff_of_true ((at_missing h).mpr b.symm)
    ((at_missing h).mpr c.symm)))

theorem transposed_swap [IsAtomic B] (h : Ample B) (k : Transposes σ g)
    (p : Point B) (n : g p ≠ p)
    (a : ∀ i : Item B, (p.val ≤ i.val ↔ (g p).val ≤ i.val) → σ i = i) :
    Function.Involutive g := by
  obtain ⟨r,t⟩ := k.onto h p
  have d : r ≠ p := fun e => n (e ▸ t)
  have b : r = g p := by_contra fun m => d ((outside_fixed h k a d m).symm.trans t)
  rw [b] at t
  intro x
  by_cases e : x = p
  · rw [e,t]
  by_cases l : x = g p
  · rw [l,t]
  rw [outside_fixed h k a e l,outside_fixed h k a e l]

theorem Transposes.involution [IsAtomic B] (k : Transposes σ g)
    (t : Function.Involutive g) : Function.Involutive σ := by
  intro i
  apply Subtype.ext
  apply Atoms.injective
  ext p
  rw [Atoms.contains,Atoms.contains,k,k,t p]

theorem first_inverse [IsAtomic B] (m : FirstMove (basic B) σ) :
    Function.Involutive σ := by
  have h := ample_of_move m.2.1
  obtain ⟨g,k,_⟩ := (sparse_maps h).mp m.1
  obtain ⟨p,n⟩ := k.active m.2.1
  obtain ⟨τ,l,t,e⟩ := k.near h (Ne.symm n)
  have d := fewer.mp (m.2.2 τ (restrict l.1) l.2.1 t)
  exact k.involution (transposed_swap h k p n fun i g => d i ((e i).mpr g))

theorem onto_iff [IsAtomic B] (m : Admissible (basic B) σ) :
    Function.Surjective σ ↔ Admissible (family B) σ := by
  by_cases h : Ample B
  · obtain ⟨_,k,_⟩ := (sparse_maps h).mp m
    constructor
    · intro t
      let v := OrderEmbedding.ofMapLEIff σ k.reflects
      let f := OrderIso.ofSurjective v t
      exact (precisely σ).mpr ⟨f,fun _ => rfl,fun _ a => OrderIso.ext (funext a)⟩
    exact fun t => (automatic (show Preserves (family B) (family B) σ from t)).2
  have e : σ = id := by_contra fun n => h (ample_of_move n)
  rw [e]
  exact iff_of_true (fun i => ⟨i,rfl⟩) (fun _ a => a)

theorem sparse_first [IsAtomic B] :
    FirstMove (basic B) σ ↔ FirstMove (family B) σ := by
  refine ⟨fun m => ⟨(onto_iff m.1).mp (first_inverse m).surjective,m.2.1,
    fun _ t => m.2.2 _ (restrict t)⟩,first_still⟩

#print axioms fixes_atom
#print axioms outside_fixed
#print axioms transposed_swap
#print axioms Transposes.involution
#print axioms first_inverse
#print axioms onto_iff
#print axioms sparse_first

end Statements.Readings.Bases

end GaloisForLFunctions.HTGeometry.Distinctions
