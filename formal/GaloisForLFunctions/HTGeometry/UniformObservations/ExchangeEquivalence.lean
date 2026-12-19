import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeTransfer

/-!
# The same maps in three descriptions

Closure under replacement, the unordered exchange and the quadratic
response have exactly the same maps of sites. Equivalently, aggregation
and pullback must both preserve the cone of decomposable inputs.
The forward and reverse operations on amplitudes need not be inverses.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

open Quadratic Transfer

variable {E F : Type*} {N : Set (Set E)} {M : Set (Set F)} {f : E → F}
    {m : E → E → E} {n : F → F → F}

theorem Preserves.pull (p : Preserves N M f) (r : Replaces N) (s : Replaces M)
    {y : F → ℂ} (k : Simple s y) : Simple r (y ∘ f) := by
  have a : square (y ∘ f) = square y ∘ Sym2.map f := by
    rw [funext_iff,Sym2.forall]
    exact fun _ _ => rfl
  rw [Simple,a,Function.comp_assoc,(naturality r s).mp p,← Function.comp_assoc,
    show square y ∘ s.exchange = _ from k]

variable [Fintype E] [Fintype F] {q : (E → ℂ) → (E → ℂ) → E → ℂ}
    {w : (F → ℂ) → (F → ℂ) → F → ℂ}

/-- Input amplitudes combine by addition at each image. Each probe
is read at all sites with the same image. -/
def Transports (q : (E → ℂ) → (E → ℂ) → E → ℂ)
    (w : (F → ℂ) → (F → ℂ) → F → ℂ) (f : E → F) : Prop :=
  ∀ x y, push f (q x (y ∘ f)) = w (push f x) y

theorem Respects.transports (a : Rule N q) (b : Rule M w)
    (h : Binary.Responds N m) (k : Binary.Responds M n) (p : Respects m n f) :
    Transports q w f := by
  intro x y
  funext i
  rw [response a h,at_input b k,push_form]
  simp only [show ∀ u v, f (m u v) = n (f u) (f v) from p]

theorem Preserves.transports (a : Rule N q) (b : Rule M w) (p : Preserves N M f) :
    Transports q w f := by
  obtain ⟨_,h⟩ := a.replaces.rectangle
  obtain ⟨_,k⟩ := b.replaces.rectangle
  rcases (maps_iff h k).mp p with t|t
  · exact t.transports a b h k
  exact t.transports a b h k.reversed

omit [Fintype F] in
/-- The two mixed coefficients count both orders of an unordered pair. -/
private theorem same {i j u v : F} (e : ∀ b c,
    test (indicator {c}) b i j + test (indicator {c}) b j i =
      test (indicator {c}) b u v + test (indicator {c}) b v u) : s(i,j) = s(u,v) := by
  by_contra t
  rw [eq_comm,Sym2.eq_iff,not_or] at t
  have p := e i j
  simp only [test_site,if_true,and_self,t.1,show ¬ (v = i ∧ u = j) from fun g => t.2 g.symm,
    if_false,add_zero] at p
  split at p <;> norm_num at p

theorem Transports.preserves (a : Rule N q) (b : Rule M w) (p : Transports q w f) :
    Preserves N M f := by
  obtain ⟨m,h⟩ := a.replaces.rectangle
  obtain ⟨n,k⟩ := b.replaces.rectangle
  apply (naturality a.replaces b.replaces).mpr
  rw [funext_iff,Sym2.forall]
  intro i j
  rw [Function.comp_apply,Function.comp_apply,a.replaces.on_pair h,Sym2.map_mk,
    Sym2.map_mk,b.replaces.on_pair k]
  apply same
  intro u v
  have eq (x : E → ℂ) := congrFun (p x (indicator {v})) u
  simp only [response a h,at_input b k,push_form] at eq
  exact cross eq i j

theorem transport_iff (a : Rule N q) (b : Rule M w) :
    Transports q w f ↔ Preserves N M f :=
  ⟨Transports.preserves a b,Preserves.transports a b⟩

theorem Preserves.aggregate (p : Preserves N M f) (r : Replaces N) (s : Replaces M)
    {x : E → ℂ} (t : Simple r x) : Simple s (push f x) := by
  obtain ⟨_,h⟩ := r.rectangle
  obtain ⟨_,k⟩ := s.rectangle
  have a := canonical h
  have b := canonical k
  apply (b.pure s _).mpr
  intro y
  obtain ⟨c,e⟩ := (a.pure r _).mp t (y ∘ f)
  exact ⟨c,by rw [← p.transports a b,e,push_scale]⟩

/-- Direct images are recovered as supports of sums of indicators.
Pulling back an indicator gives exactly the inverse image indicator. -/
theorem cone_iff (r : Replaces N) (s : Replaces M) :
    Preserves N M f ↔
      (∀ x, Simple r x → Simple s (push f x)) ∧ (∀ y, Simple s y → Simple r (y ∘ f)) := by
  refine ⟨fun p => ⟨fun _ t => p.aggregate r s t,fun _ t => p.pull r s t⟩,?_⟩
  rintro ⟨forward,back⟩
  constructor
  · intro S h
    have e := (forward _ ((region_indicator r _).mp h)).support
    rwa [support] at e
  intro T k
  apply (region_indicator r _).mpr
  have e : indicator (f ⁻¹' T) = indicator T ∘ f := by
    funext x
    simp only [indicator,Set.mem_preimage,Function.comp_apply]
  rw [e]
  exact back _ ((region_indicator s _).mp k)

theorem line_iff_transport (a : Rule N q) (b : Rule M w) :
    Transports q w f ↔
      (∀ x, Line q x → Line w (push f x)) ∧ (∀ y, Line w y → Line q (y ∘ f)) := by
  rw [transport_iff a b,cone_iff a.replaces b.replaces]
  simp only [a.pure,b.pure]

omit [Fintype F] in
private theorem push_sub (f : E → F) (x y : E → ℂ) :
    push f (x-y) = push f x - push f y := by
  funext a
  rw [Pi.sub_apply,push,push,push,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases t : f i = a <;> simp only [t,if_true,if_false,Pi.sub_apply,sub_zero]

omit [Fintype F] in
private theorem push_add (f : E → F) (x y : E → ℂ) :
    push f (x+y) = push f x + push f y := by
  have e := push_sub f (x+y) y
  rw [add_sub_cancel_right] at e
  exact (eq_sub_iff_add_eq.mp e).symm

/-- The middle slot has the opposite variance. For a nonbijective
map the probe is pulled back before taking the product. -/
theorem product_iff (a : Rule N q) (b : Rule M w) :
    Preserves N M f ↔ ∀ x y z, push f (polarize q x (y ∘ f) z) =
      polarize w (push f x) y (push f z) := by
  rw [← transport_iff a b]
  constructor
  · intro t x y z
    rw [polarize,polarize,push_scale,push_sub,push_sub,t,t,t,push_add]
  intro p x y
  have e := p x y x
  change push f (diagonalOf (polarize q) x (y ∘ f)) =
    diagonalOf (polarize w) (push f x) y at e
  rwa [a.algebra.2.2,b.algebra.2.2] at e

#print axioms Preserves.pull
#print axioms Preserves.transports
#print axioms Transports.preserves
#print axioms transport_iff
#print axioms Preserves.aggregate
#print axioms cone_iff
#print axioms line_iff_transport
#print axioms product_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
