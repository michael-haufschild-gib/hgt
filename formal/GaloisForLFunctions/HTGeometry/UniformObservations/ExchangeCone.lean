import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeMaps
import GaloisForLFunctions.HTGeometry.UniformObservations.SharedReconstruction

/-!
# One exchange, a closure geometry and a cone

A map intertwines the two unordered pair involutions exactly when it
preserves regions under images and inverse images. Squaring amplitudes
on unordered pairs gives a fixed point equation. Its solutions are
precisely the decomposable tensors in the reconstructed coordinates.
Region indicators and supports recover the original closure geometry.
-/

open Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

open Quadratic
open GaloisForLFunctions.HTGeometry

variable {E F : Type*} {N : Set (Set E)} {M : Set (Set F)}
    {m : E → E → E} {f : E → F}

theorem naturality (r : Replaces N) (s : Replaces M) :
    Preserves N M f ↔ Sym2.map f ∘ r.exchange = s.exchange ∘ Sym2.map f := by
  obtain ⟨m,h⟩ := r.rectangle
  obtain ⟨n,k⟩ := s.rectangle
  have e : Sym2.map f ∘ r.exchange = s.exchange ∘ Sym2.map f ↔
      ∀ x y, (f (m x y) = n (f x) (f y) ∧ f (m y x) = n (f y) (f x)) ∨
        (f (m x y) = n (f y) (f x) ∧ f (m y x) = n (f x) (f y)) := by
    rw [funext_iff,Sym2.forall]
    simp only [Function.comp_apply,r.on_pair h,Sym2.map_mk,s.on_pair k,Sym2.eq_iff]
  rw [e]
  constructor
  · intro p x y
    rcases (maps_iff h k).mp p with u|u
    · exact .inl ⟨u x y,u y x⟩
    exact .inr ⟨u x y,u y x⟩
  intro p
  constructor
  · intro S a
    apply (region_iff k).mpr
    rintro _ _ ⟨x,l,rfl⟩ ⟨y,t,rfl⟩
    rcases p x y with u|u
    · exact ⟨_,(region_iff h).mp a l t,u.1⟩
    exact ⟨_,(region_iff h).mp a t l,u.2⟩
  intro T b
  apply (region_iff h).mpr
  intro x y l t
  rw [Set.mem_preimage]
  rcases p x y with u|u
  · rw [u.1]
    exact (region_iff k).mp b l t
  rw [u.1]
  exact (region_iff k).mp b t l

/-- The square of a vector has one value per unordered pair. -/
def square (x : E → ℂ) : Sym2 E → ℂ :=
  Sym2.lift ⟨fun i j => x i * x j,fun _ _ => mul_comm _ _⟩

theorem square_pair (x : E → ℂ) (i j : E) : square x s(i,j) = x i * x j := rfl

def Simple (r : Replaces N) (x : E → ℂ) : Prop := square x ∘ r.exchange = square x

theorem simple_iff (r : Replaces N) (h : Binary.Responds N m) (x : E → ℂ) :
    Simple r x ↔ ∀ a b, x (m a b) * x (m b a) = x a * x b := by
  rw [Simple,funext_iff,Sym2.forall]
  simp only [Function.comp_apply,r.on_pair h,square_pair]

theorem Simple.support {r : Replaces N} {x : E → ℂ} (p : Simple r x) :
    Region N {a | x a ≠ 0} := by
  obtain ⟨m,h⟩ := r.rectangle
  apply (region_iff h).mpr
  intro a b u v
  exact left_ne_zero_of_mul (show x (m a b) * x (m b a) ≠ 0 by
    rw [(simple_iff r h x).mp p]
    exact mul_ne_zero u v)

theorem region_indicator (r : Replaces N) (S : Set E) :
    Region N S ↔ Simple r (indicator S) := by
  obtain ⟨m,h⟩ := r.rectangle
  constructor
  · intro t
    have k := (region_iff h).mp t
    apply (simple_iff r h _).mpr
    intro x y
    have e : m x y ∈ S ∧ m y x ∈ S ↔ x ∈ S ∧ y ∈ S := by
      refine ⟨fun p => ⟨?_,?_⟩,fun p => ⟨k p.1 p.2,k p.2 p.1⟩⟩
      · simpa only [h.exchange_back] using k p.1 p.2
      simpa only [h.exchange_back] using k p.2 p.1
    have z (i j) : indicator S i * indicator S j = if i ∈ S ∧ j ∈ S then 1 else 0 := by
      by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [indicator,a,b]
    simp only [z,e]
  intro p
  have e : {a | indicator S a ≠ 0} = S := by
    ext a
    by_cases t : a ∈ S <;> simp [indicator,t]
  exact e ▸ p.support

variable [Fintype E] {q : (E → ℂ) → (E → ℂ) → E → ℂ}

theorem simple_fixed (r : Replaces N) (x : E → ℂ) : Simple r x ↔ Fixed N x := by
  obtain ⟨_,h⟩ := r.rectangle
  rw [simple_iff r h,Fixed]
  simp only [h.signal_eq]

theorem simple_tensor (r : Replaces N) (h : Binary.Responds N m) (x : E → ℂ) :
    Simple r x ↔ ∃ u v, h.matrix x = criticalHorizonSegreTensor u v :=
  (simple_fixed _ _).trans ((h.pairs.lossless.maximal_iff _).symm.trans (h.peak_iff x))

theorem Rule.pure (g : Rule N q) (r : Replaces N) (x : E → ℂ) :
    Simple r x ↔ Line q x := by
  rw [g.formula,line_iff,simple_fixed]

/-- The full law is a contraction of the exchanged square. -/
theorem Rule.contract (g : Rule N q) (r : Replaces N) (x y : E → ℂ) (i : E) :
    q x y i = ∑ j, square x (r.exchange s(i,j)) * conj (y j) := by
  obtain ⟨_,h⟩ := r.rectangle
  simp only [g.formula,Q,h.signal_eq,r.on_pair h,square_pair]

#print axioms naturality
#print axioms simple_iff
#print axioms Simple.support
#print axioms region_indicator
#print axioms simple_tensor
#print axioms Rule.pure
#print axioms Rule.contract

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
