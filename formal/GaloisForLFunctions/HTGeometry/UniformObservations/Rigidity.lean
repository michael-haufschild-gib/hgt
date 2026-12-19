import GaloisForLFunctions.HTGeometry.UniformObservations.JointReadings
import GaloisForLFunctions.HTGeometry.UniformObservations.Representatives

/-!
# Rigidity of the unlabelled observation space

Any partial correspondence preserving the successful tests extends to a
bijection preserving them all. The number of joint extensions of each sign
pattern gives the one-point extension. In particular the cyclic construction
classifies the optimum up to a single simultaneous relabelling.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X Y : Type*} [Fintype X]

def Matches (T : Table X) (U : Table Y) (D : Finset X) (f : X → Y) : Prop :=
  ∀ x ∈ D, ∀ z ∈ D, ∀ i, i ∣ Fintype.card X → (T i x z ↔ U i (f x) (f z))

variable [Nonempty X] [Fintype Y] [Nonempty Y] {T : Table X} {U : Table Y}
  {D : Finset X} {f : X → Y}

private theorem copy_point (h : Optimal T) (g : Optimal U) (eq : Fintype.card X = Fintype.card Y)
    (m : Matches T U D f) (x : X) :
    ∃ y : Y, ∀ a ∈ D, ∀ i, i ∣ Fintype.card X → (T i a x ↔ U i (f a) y) := by
  let I := ↥D × ↥(Fintype.card X).divisors
  let d := fun p : I => p.2.val
  let c := fun p : I => p.1.val
  have hd (p : I) : d p ∣ Fintype.card X := (Nat.mem_divisors.mp p.2.property).1
  let yes := univ.filter fun p : I => T (d p) (c p) x
  let no := univ.filter fun p : I => ¬ T (d p) (c p) x
  have same (p q : I) := m (c p) p.1.property (c q) q.1.property _
    (Nat.lcm_dvd (hd p) (hd q))
  have counts := pattern_card_eq h g eq hd c (f ∘ c) same yes no
  have hx : x ∈ pattern T c d yes no := mem_pattern.mpr
    ⟨fun _ hp => (mem_filter.mp hp).2, fun _ hp => (mem_filter.mp hp).2⟩
  have pos : 0 < (pattern U (f ∘ c) d yes no).card := by
    rw [← counts]
    exact card_pos.mpr ⟨x, hx⟩
  obtain ⟨y, hy⟩ := card_pos.mp pos
  obtain ⟨posY, negY⟩ := mem_pattern.mp hy
  refine ⟨y, fun a ha i hi => ?_⟩
  let p : I := (⟨a, ha⟩, ⟨i, Nat.mem_divisors.mpr ⟨hi, Fintype.card_pos.ne'⟩⟩)
  exact ⟨fun r => posY p (mem_filter.mpr ⟨mem_univ _,r⟩),
    fun r => by_contra fun nr => negY p (mem_filter.mpr ⟨mem_univ _,nr⟩) r⟩

private theorem enlarge (h : Optimal T) (g : Optimal U) (eq : Fintype.card X = Fintype.card Y)
    (m : Matches T U D f) (x : X) :
    ∃ f' : X → Y, Matches T U (insert x D) f' ∧ ∀ a ∈ D, f' a = f a := by
  by_cases hx : x ∈ D
  · rw [insert_eq_of_mem hx]
    exact ⟨f, m, fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ := copy_point h g eq m x
  let f' := Function.update f x y
  have old (a : X) (ha : a ∈ D) : f' a = f a :=
    Function.update_of_ne (show a ≠ x from fun ax => hx (ax ▸ ha)) y f
  have here : f' x = y := Function.update_self _ _ _
  refine ⟨f', ?_, old⟩
  intro a ha b hb i hi
  rcases mem_insert.mp ha with rfl | ad
  · rcases mem_insert.mp hb with rfl | bd
    · exact iff_of_true ((T i).iseqv.refl _) ((U i).iseqv.refl _)
    · rw [here, old b bd]
      exact ⟨fun p => (U i).iseqv.symm ((hy b bd i hi).mp ((T i).iseqv.symm p)),
        fun p => (T i).iseqv.symm ((hy b bd i hi).mpr ((U i).iseqv.symm p))⟩
  · rcases mem_insert.mp hb with rfl | bd
    · rw [old a ad, here]
      exact hy a ad i hi
    · rw [old a ad, old b bd]
      exact m a ad b bd i hi

/-- Every partial isometry of the partition geometry extends to a global one. -/
theorem extend (h : Optimal T) (g : Optimal U) (eq : Fintype.card X = Fintype.card Y)
    (m : Matches T U D f) :
    ∃ e : X ≃ Y, (∀ a ∈ D, e a = f a) ∧
      ∀ i, i ∣ Fintype.card X → ∀ a b, T i a b ↔ U i (e a) (e b) := by
  have step (E : Finset X) :
      ∃ k : X → Y, Matches T U (D ∪ E) k ∧ ∀ a ∈ D, k a = f a := by
    induction E using Finset.induction_on with
    | empty => rw [union_empty]; exact ⟨f, m, fun _ _ => rfl⟩
    | @insert x E _ ih =>
      obtain ⟨k, mk, fixed⟩ := ih
      obtain ⟨l, ml, fix⟩ := enlarge h g eq mk x
      rw [union_insert]
      exact ⟨l, ml, fun a ha => (fix a (mem_union_left E ha)).trans (fixed a ha)⟩
  obtain ⟨k, mk, fixed⟩ := step univ
  have full (a : X) : a ∈ D ∪ univ := mem_union_right _ (mem_univ _)
  have all (i : ℕ) (hi : i ∣ Fintype.card X) (a b : X) :=
    mk a (full a) b (full b) i hi
  have inj : Function.Injective k := by
    intro a b hab
    have d := all 1 (one_dvd _) a b
    rw [h.discrete, g.discrete, Setoid.bot_def, Setoid.bot_def] at d
    exact d.mpr hab
  exact ⟨Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨inj, eq⟩),
    fixed, all⟩

theorem unmarked_equiv (h : Optimal T) (g : Optimal U) (eq : Fintype.card X = Fintype.card Y) :
    ∃ e : X ≃ Y, ∀ i, i ∣ Fintype.card X → ∀ a b, T i a b ↔ U i (e a) (e b) := by
  let f : X → Y := fun _ => Classical.arbitrary Y
  have m : Matches T U ∅ f := fun _ ha => (notMem_empty _ ha).elim
  obtain ⟨e, _, he⟩ := extend h g eq m
  exact ⟨e, he⟩

/-- A point can always be moved while preserving every successful test simultaneously. -/
theorem Optimal.homogeneous (h : Optimal T) (x y : X) :
    ∃ e : Equiv.Perm X, e x = y ∧ ∀ i, i ∣ Fintype.card X → Transports e (T i) (T i) := by
  let f : X → X := fun _ => y
  have m : Matches T T {x} f := by
    intro a ha b hb i _
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
    exact iff_of_true ((T i).iseqv.refl _) ((T i).iseqv.refl _)
  obtain ⟨e, fix, he⟩ := extend h h rfl m
  exact ⟨e, fix x (mem_singleton_self _), he⟩

/-- Cyclic coordinates for *every* optimum, without specifying a cyclic action. -/
theorem Optimal.cyclic_coordinates (h : Optimal T) :
    ∃ e : X ≃ ZMod (Fintype.card X), ∀ i, i ∣ Fintype.card X → T i = cyclic e i := by
  letI : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivOfCardEq (α := X) (ZMod.card (Fintype.card X)).symm
  have g : Optimal (cyclic e) := by
    refine (optimal_iff _).mpr fun i j hi _ => ?_
    rw [cyclic_inf]
    exact cyclic_uniform e (dvd_trans (Nat.gcd_dvd_left i j) hi)
  obtain ⟨k, hk⟩ := unmarked_equiv h g rfl
  exact ⟨k.trans e, fun i hi => Setoid.ext (hk i hi)⟩

/-- One relabelling, shared by the entire family, identifies the exact cyclic model. -/
theorem Complete.classification {C : Set (Setoid X)} (c : Complete C) :
    ∃ e : X ≃ ZMod (Fintype.card X), ∀ R, R ∈ C ↔
      ∃ i, i ∣ Fintype.card X ∧ R = cyclic e i := by
  obtain ⟨T, h, rfl⟩ := c.table
  obtain ⟨e, he⟩ := h.cyclic_coordinates
  refine ⟨e, fun R => ?_⟩
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi.dvd_card, he i hi.dvd_card⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, h.uniform hi, he i hi⟩

#print axioms extend
#print axioms unmarked_equiv
#print axioms Optimal.homogeneous
#print axioms Optimal.cyclic_coordinates
#print axioms Complete.classification

end GaloisForLFunctions.HTGeometry.UniformObservations
