import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientConnectingMaps

/-! Exactness of the cyclic sequence makes the Herbrand quotient multiplicative. -/

namespace GroundTheory.GroupCoh

section ShortExact

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {fA gA : A →+ A} {fB gB : B →+ B} {fC gC : C →+ C} {i : A →+ B} {p : B →+ C}

theorem natCard_kerModRange_hexagon (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    Nat.card (KerModRange fA gA) * Nat.card (KerModRange fC gC) * Nat.card (KerModRange gB fB) =
      Nat.card (KerModRange fB gB) * Nat.card (KerModRange gA fA) *
        Nat.card (KerModRange gC fC) :=
  natCard_hexagon (KerModRange.map i hfi hgi) (KerModRange.map p hfp hgp)
    (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB) (KerModRange.map i hgi hfi)
    (KerModRange.map p hgp hfp) (connecting hi hp hex hgi hfi hgp hfp hgfB hfgB)
    (range_connecting hi hp hex hgi hfi hgp hfp hgfB hfgB).symm
    (KerModRange.ker_map_eq_range_map hi hp hex hfi hgi hfp hgp hfgB)
    (ker_connecting hi hp hex hfi hgi hfp hgp hfgB hgfB)
    (range_connecting hi hp hex hfi hgi hfp hgp hfgB hgfB).symm
    (KerModRange.ker_map_eq_range_map hi hp hex hgi hfi hgp hfp hgfB)
    (ker_connecting hi hp hex hgi hfi hgp hfp hgfB hfgB)

theorem HasHerbrandQuotient.of_shortExact_left_right (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (hA : HasHerbrandQuotient fA gA) (hC : HasHerbrandQuotient fC gC) :
    HasHerbrandQuotient fB gB := by
  have := hA.1; have := hA.2; have := hC.1; have := hC.2
  exact ⟨finite_of_exact (KerModRange.map i hfi hgi) (KerModRange.map p hfp hgp)
      (KerModRange.ker_map_eq_range_map hi hp hex hfi hgi hfp hgp hfgB),
    finite_of_exact (KerModRange.map i hgi hfi) (KerModRange.map p hgp hfp)
      (KerModRange.ker_map_eq_range_map hi hp hex hgi hfi hgp hfp hgfB)⟩

theorem HasHerbrandQuotient.of_shortExact_left_mid (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (hA : HasHerbrandQuotient fA gA) (hB : HasHerbrandQuotient fB gB) :
    HasHerbrandQuotient fC gC := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2
  exact ⟨finite_of_exact (KerModRange.map p hfp hgp) (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB)
      (ker_connecting hi hp hex hfi hgi hfp hgp hfgB hgfB),
    finite_of_exact (KerModRange.map p hgp hfp) (connecting hi hp hex hgi hfi hgp hfp hgfB hfgB)
      (ker_connecting hi hp hex hgi hfi hgp hfp hgfB hfgB)⟩

theorem HasHerbrandQuotient.of_shortExact_mid_right (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (hB : HasHerbrandQuotient fB gB) (hC : HasHerbrandQuotient fC gC) :
    HasHerbrandQuotient fA gA := by
  have := hB.1; have := hB.2; have := hC.1; have := hC.2
  exact ⟨finite_of_exact (connecting hi hp hex hgi hfi hgp hfp hgfB hfgB) (KerModRange.map i hfi hgi)
      (range_connecting hi hp hex hgi hfi hgp hfp hgfB hfgB).symm,
    finite_of_exact (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB) (KerModRange.map i hgi hfi)
      (range_connecting hi hp hex hfi hgi hfp hgp hfgB hgfB).symm⟩

theorem herbrandQuotient_eq_mul_of_shortExact (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (hA : HasHerbrandQuotient fA gA) (hC : HasHerbrandQuotient fC gC) :
    herbrandQuotient fB gB = herbrandQuotient fA gA * herbrandQuotient fC gC := by
  have hB := HasHerbrandQuotient.of_shortExact_left_right hi hp hex hfi hgi hfp hgp hfgB hgfB hA hC
  have h := natCard_kerModRange_hexagon hi hp hex hfi hgi hfp hgp hfgB hgfB
  have := hA.2; have := hB.2; have := hC.2
  have h4 : (Nat.card (KerModRange gA fA) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h5 : (Nat.card (KerModRange gB fB) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h6 : (Nat.card (KerModRange gC fC) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h' : (Nat.card (KerModRange fA gA) : ℚ) * Nat.card (KerModRange fC gC) *
      Nat.card (KerModRange gB fB) = (Nat.card (KerModRange fB gB) : ℚ) *
        Nat.card (KerModRange gA fA) * Nat.card (KerModRange gC fC) := by
    exact_mod_cast h
  rw [herbrandQuotient, herbrandQuotient, herbrandQuotient, div_mul_div_comm,
    div_eq_div_iff h5 (mul_ne_zero h4 h6)]
  linear_combination -h'

theorem hasHerbrandQuotient_iff_of_shortExact_of_finite [Finite C] (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    HasHerbrandQuotient fA gA ↔ HasHerbrandQuotient fB gB :=
  ⟨fun hA => HasHerbrandQuotient.of_shortExact_left_right hi hp hex hfi hgi hfp hgp hfgB hgfB hA
      (hasHerbrandQuotient_of_finite _ _),
    fun hB => HasHerbrandQuotient.of_shortExact_mid_right hi hp hex hfi hgi hfp hgp hfgB hgfB hB
      (hasHerbrandQuotient_of_finite _ _)⟩

theorem herbrandQuotient_eq_of_shortExact_of_finite [Finite C] (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    herbrandQuotient fA gA = herbrandQuotient fB gB := by
  have hfgC : ∀ c, fC (gC c) = 0 := by
    intro c
    obtain ⟨b, rfl⟩ := hp c
    rw [← hgp, ← hfp, hfgB, map_zero]
  have hgfC : ∀ c, gC (fC c) = 0 := by
    intro c
    obtain ⟨b, rfl⟩ := hp c
    rw [← hfp, ← hgp, hgfB, map_zero]
  have h := natCard_kerModRange_hexagon hi hp hex hfi hgi hfp hgp hfgB hgfB
  rw [natCard_kerModRange_eq_of_finite hfgC hgfC] at h
  have h3 : 0 < Nat.card (KerModRange gC fC) := Nat.card_pos
  have h15 : Nat.card (KerModRange fA gA) * Nat.card (KerModRange gB fB) =
      Nat.card (KerModRange fB gB) * Nat.card (KerModRange gA fA) := by
    apply Nat.eq_of_mul_eq_mul_right h3
    calc _ = Nat.card (KerModRange fA gA) * Nat.card (KerModRange gC fC) *
          Nat.card (KerModRange gB fB) := by ring
      _ = _ := h
  by_cases h4 : Finite (KerModRange gA fA)
  · have h5 : Finite (KerModRange gB fB) :=
      finite_of_exact (KerModRange.map i hgi hfi) (KerModRange.map p hgp hfp)
        (KerModRange.ker_map_eq_range_map hi hp hex hgi hfi hgp hfp hgfB)
    have h4' : (Nat.card (KerModRange gA fA) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have h5' : (Nat.card (KerModRange gB fB) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [herbrandQuotient, herbrandQuotient, div_eq_div_iff h4' h5']
    exact_mod_cast h15
  · have h5 : ¬ Finite (KerModRange gB fB) := fun h5 =>
      h4 (finite_of_exact (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB)
        (KerModRange.map i hgi hfi) (range_connecting hi hp hex hfi hgi hfp hgp hfgB hgfB).symm)
    rw [not_finite_iff_infinite] at h4 h5
    rw [herbrandQuotient, herbrandQuotient, Nat.card_eq_zero_of_infinite (α := KerModRange gA fA),
      Nat.card_eq_zero_of_infinite (α := KerModRange gB fB)]
    simp

end ShortExact

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.herbrandQuotient_eq_mul_of_shortExact
