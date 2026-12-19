import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeFromCounts

/-!
# Reading order independence from the table

A successive outcome must agree on every recorded answer.
For different first exchanges, equality in the two orders is
precisely disjointness of their changed questions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem Code.affects (d : Reduced a) (b : Code a f s) :
    a i ∈ changed (Set.range a) f ↔ s i ≠ i :=
  ⟨fun t n => t.2 ((b i).trans (congrArg a n)),
    fun n => ⟨Set.mem_range_self i,fun e => n (d.1 ((b i).symm.trans e))⟩⟩

theorem Code.positions (d : Reduced a) (b : Code a f (swap i j)) (n : i ≠ j) :
    changed (Set.range a) f = {a i,a j} := by
  ext D
  constructor
  · intro l
    obtain ⟨r,rfl⟩ := l.1
    have t := (b.affects d).mp l
    by_cases u : r = i
    · exact .inl (congrArg _ u)
    exact .inr (congrArg a (by_contra fun k => t (swap_apply_of_ne_of_ne u k)))
  rintro (rfl|rfl)
  · rw [b.affects d,swap_apply_left]
    exact n.symm
  rw [b.affects d,swap_apply_right]
  exact n

theorem common_end (n : i ≠ j) (m : i ≠ q)
    (e : (swap i q : Q → Q) ∘ swap i j = (swap i j : Q → Q) ∘ swap i q) : j = q := by
  by_contra l
  have t := congrFun e i
  rw [Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_left,
    swap_apply_of_ne_of_ne n.symm l,swap_apply_of_ne_of_ne m.symm (Ne.symm l)] at t
  exact l t

theorem Separate.commute (l : Separate i j p q) :
    (swap p q : Q → Q) ∘ swap i j = (swap i j : Q → Q) ∘ swap p q := by
  obtain ⟨_,_,ip,iq,jp,jq⟩ := l
  funext z
  rw [Function.comp_apply,Function.comp_apply]
  by_cases zi : z = i
  · rw [zi,swap_apply_left,swap_apply_of_ne_of_ne ip iq,swap_apply_left,
      swap_apply_of_ne_of_ne jp jq]
  by_cases zj : z = j
  · rw [zj,swap_apply_right,swap_apply_of_ne_of_ne jp jq,swap_apply_right,
      swap_apply_of_ne_of_ne ip iq]
  rw [swap_apply_of_ne_of_ne zi zj]
  by_cases zp : z = p
  · rw [zp,swap_apply_left,swap_apply_of_ne_of_ne iq.symm jq.symm]
  by_cases zq : z = q
  · rw [zq,swap_apply_right,swap_apply_of_ne_of_ne ip.symm jp.symm]
  rw [swap_apply_of_ne_of_ne zp zq,swap_apply_of_ne_of_ne zi zj]

theorem Code.different (d : Reduced a) (n : i ≠ j) (m : p ≠ q)
    (b : Code a f (swap i j)) (c : Code a g (swap p q))
    (l : f ≠ g) (t : f ∘ g = g ∘ f) : i ≠ p := by
  rintro rfl
  have e := (b.comp c).faithful d (by rw [t]; exact c.comp b)
  have v := common_end n m e
  exact l (b.unique d (by rw [v]; exact c))

theorem order_independent (d : Reduced a) (b : Elementary a f) (c : Elementary a g)
    (l : f ≠ g) :
    (∃ k, After (Set.range a) f g k ∧ After (Set.range a) g f k) ↔
      Disjoint (changed (Set.range a) f) (changed (Set.range a) g) := by
  obtain ⟨i,j,n,b⟩ := b
  obtain ⟨p,q,m,c⟩ := c
  rw [b.positions d n,c.positions d m]
  constructor
  · rintro ⟨k,u,v⟩
    have t := ((outcome d.separates).mp u).symm.trans ((outcome d.separates).mp v)
    have r : Code a f (swap j i) := by rw [swap_comm]; exact b
    have s : Code a g (swap q p) := by rw [swap_comm]; exact c
    rw [Set.disjoint_left]
    rintro z (rfl|rfl) (w|w)
    · exact b.different d n m c l t (d.1 w)
    · exact b.different d n m.symm s l t (d.1 w)
    · exact r.different d n.symm m c l t (d.1 w)
    exact r.different d n.symm m.symm s l t (d.1 w)
  intro k
  have h := Set.disjoint_left.mp k
  have e : Separate i j p q := ⟨n,m,
    fun t => h (.inl rfl) (.inl (congrArg a t)),
    fun t => h (.inl rfl) (.inr (congrArg a t)),
    fun t => h (.inr rfl) (.inl (congrArg a t)),
    fun t => h (.inr rfl) (.inr (congrArg a t))⟩
  refine ⟨_,(outcome d.separates).mpr rfl,(outcome d.separates).mpr ?_⟩
  exact (b.comp c).unique d (by rw [e.commute]; exact c.comp b)

#print axioms Code.affects
#print axioms Code.positions
#print axioms common_end
#print axioms Separate.commute
#print axioms Code.different
#print axioms order_independent

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
