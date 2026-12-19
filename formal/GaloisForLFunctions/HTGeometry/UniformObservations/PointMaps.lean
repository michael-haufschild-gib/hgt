import GaloisForLFunctions.HTGeometry.UniformObservations.Duality

/-!
# Orbits of pairs and equivariant point dynamics

The smallest identification labels the orbits of ordered pairs. A deterministic
map built without breaking simultaneous symmetry can only use a singleton
orbit of a point stabilizer. This leaves the identity and, at even size, a
unique fixed-point-free involution.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} {C : Set (Setoid X)}

/-- No relabelling that respects the observations changes the proposed motion. -/
def Equivariant (C : Set (Setoid X)) (f : X → X) : Prop :=
  ∀ e, Symmetry C e → ∀ x, f (e x) = e (f x)

variable [Fintype X] [Nonempty X] {T : Table X}

theorem Optimal.preserve_loss (h : Optimal T) {e : Equiv.Perm X}
    (he : Symmetry (readings T) e) (x y : X) :
    loss T (e x) (e y) = loss T x y := by
  have p (i : ℕ) (hi : i ∣ Fintype.card X) :=
    he (T i) ⟨i, h.uniform hi, rfl⟩ x y
  apply Nat.dvd_antisymm
  · exact (h.rel_iff (h.loss_dvd x y) _ _).mp
      ((p _ (h.loss_dvd x y)).mp (h.loss_spec x y).2)
  · exact (h.rel_iff (h.loss_dvd (e x) (e y)) _ _).mp
      ((p _ (h.loss_dvd (e x) (e y))).mpr (h.loss_spec _ _).2)

/-- The stabilizer of a point acts transitively on every shell about it. -/
theorem Optimal.stabilizer_orbit (h : Optimal T) (x y z : X) :
    loss T x y = loss T x z ↔
      ∃ e : Equiv.Perm X, Symmetry (readings T) e ∧ e x = x ∧ e y = z := by
  constructor
  · intro eq
    by_cases xy : x = y
    · subst y
      have xz := (h.loss_one_iff x z).mp (eq.symm.trans ((h.loss_one_iff x x).mpr rfl))
      exact ⟨Equiv.refl _, fun _ _ _ _ => Iff.rfl, rfl, xz⟩
    let f := Function.update (id : X → X) y z
    have fx : f x = x := Function.update_of_ne xy _ _
    have fy : f y = z := Function.update_self _ _ _
    have m : Matches T T {x, y} f := by
      intro a ha b hb i hi
      rw [h.rel_iff hi, h.rel_iff hi]
      have he : loss T a b = loss T (f a) (f b) := by
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rw [fx]
        · rw [fx, fy, eq]
        · rw [fy, fx, h.loss_symm, h.loss_symm z _, eq]
        · exact ((h.loss_one_iff _ _).mpr rfl).trans ((h.loss_one_iff _ _).mpr rfl).symm
      rw [he]
    obtain ⟨e, fix, all⟩ := extend h h rfl m
    refine ⟨e, ?_, (fix _ (by simp)).trans fx, (fix _ (by simp)).trans fy⟩
    rintro _ ⟨i, hu, rfl⟩
    exact all i hu.dvd_card
  · rintro ⟨e, he, ex, ey⟩
    have p := h.preserve_loss he x y
    rw [ex, ey] at p
    exact p.symm

/-- The observed count is exactly the size of the orbit of the second point. -/
theorem Complete.orbit_count (c : Complete C) (x y : X) :
    (univ.filter fun z => ∃ e : Equiv.Perm X, Symmetry C e ∧ e x = x ∧ e y = z).card =
      (sizes C x y).1.totient := by
  obtain ⟨T, h, rfl⟩ := c.table
  have E : (univ.filter fun z => ∃ e : Equiv.Perm X,
      Symmetry (readings T) e ∧ e x = x ∧ e y = z) =
      univ.filter fun z => loss T x z = loss T x y := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact (h.stabilizer_orbit x y z).symm.trans eq_comm
  rw [E, h.sizes_eq]
  exact h.shell_eq x (h.loss_dvd x y)

private theorem forced_size (c : Complete C) {f : X → X} (hf : Equivariant C f) (x : X) :
    (sizes C x (f x)).1 = 1 ∨ (sizes C x (f x)).1 = 2 := by
  rw [← Nat.totient_eq_one_iff, ← c.orbit_count, card_eq_one]
  refine ⟨f x, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _, Equiv.refl _, fun _ _ _ _ => Iff.rfl, rfl, rfl⟩
  · intro y hy
    obtain ⟨e, he, ex, ef⟩ := (mem_filter.mp hy).2
    rw [← ef, ← hf e he, ex]

private theorem unique_partner (h : Optimal T) (even : 2 ∣ Fintype.card X) (x : X) :
    ∃! y, loss T x y = 2 := by
  have card := h.shell_eq x even
  rw [shell, Nat.totient_two, card_eq_one_iff_existsUnique] at card
  simpa only [mem_filter, mem_univ, true_and] using card

/-- Exactly the identity and the displacement of size two are equivariant. -/
theorem Complete.equivariant_iff (c : Complete C) (f : X → X) :
    Equivariant C f ↔ f = id ∨ ∀ x, (sizes C x (f x)).1 = 2 := by
  constructor
  · intro hf
    let x := Classical.arbitrary X
    obtain left | right := forced_size c hf x
    · left
      have fixed : x = f x := by
        obtain ⟨T, h, rfl⟩ := c.table
        rw [h.sizes_eq] at left
        exact (h.loss_one_iff _ _).mp left
      funext y
      obtain ⟨e, ex, he⟩ := ((simultaneous_iff C).mpr c).1 x y
      exact (congrArg f ex.symm).trans ((hf e he x).trans ((congrArg e fixed.symm).trans ex))
    · right
      intro y
      obtain ⟨e, ex, he⟩ := ((simultaneous_iff C).mpr c).1 x y
      obtain ⟨T, h, rfl⟩ := c.table
      rw [← ex, hf e he, h.sizes_eq]
      rw [h.sizes_eq] at right
      exact (h.preserve_loss he x (f x)).trans right
  · rintro (rfl | all)
    · exact fun _ _ _ => rfl
    · obtain ⟨T, h, rfl⟩ := c.table
      have two (x : X) : loss T x (f x) = 2 := by
        have he := all x
        rw [h.sizes_eq] at he
        exact he
      intro e he x
      have even := h.loss_dvd x (f x)
      rw [two] at even
      exact (unique_partner h even (e x)).unique (two (e x))
        ((h.preserve_loss he x (f x)).trans (two x))

theorem Complete.second_motion (c : Complete C) :
    (∃! f : X → X, Equivariant C f ∧ f ≠ id) ↔ 2 ∣ Fintype.card X := by
  obtain ⟨T, h, rfl⟩ := c.table
  constructor
  · rintro ⟨f, ⟨hf, ne⟩, _⟩
    let x := Classical.arbitrary X
    have two := ((c.equivariant_iff f).mp hf).resolve_left ne x
    rw [h.sizes_eq] at two
    exact (show loss T x (f x) = 2 from two) ▸ h.loss_dvd x (f x)
  · intro even
    choose f hf using fun x => (unique_partner h even x).exists
    refine ⟨f, ⟨(c.equivariant_iff f).mpr (.inr ?_), ?_⟩, ?_⟩
    · intro x
      rw [h.sizes_eq]
      exact hf x
    · intro e
      let x := Classical.arbitrary X
      have q := hf x
      rw [e, id_eq, (h.loss_one_iff x x).mpr rfl] at q
      exact Nat.one_ne_zero (Nat.succ.inj q).symm
    · rintro g ⟨hg, ne⟩
      funext x
      have two := ((c.equivariant_iff g).mp hg).resolve_left ne x
      rw [h.sizes_eq] at two
      exact (unique_partner h even x).unique two (hf x)

theorem Complete.involutive (c : Complete C) {f : X → X} (hf : Equivariant C f) :
    Function.Involutive f := by
  rcases (c.equivariant_iff f).mp hf with rfl | two
  · exact fun _ => rfl
  obtain ⟨T, h, rfl⟩ := c.table
  have step (x : X) : loss T x (f x) = 2 := by
    have r := two x
    rw [h.sizes_eq] at r
    exact r
  intro x
  have even := h.loss_dvd x (f x)
  rw [step] at even
  exact (unique_partner h even (f x)).unique (step (f x)) ((h.loss_symm _ _).trans (step x))

#print axioms Optimal.stabilizer_orbit
#print axioms Complete.orbit_count
#print axioms Complete.equivariant_iff
#print axioms Complete.second_motion
#print axioms Complete.involutive

end GaloisForLFunctions.HTGeometry.UniformObservations
