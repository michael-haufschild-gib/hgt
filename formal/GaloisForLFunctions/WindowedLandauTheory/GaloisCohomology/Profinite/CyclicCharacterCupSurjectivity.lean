import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCharacterCupClass

/-! The sum of a cyclic two-cocycle along a generator is fixed.
Subtracting its carry class leaves a coboundary. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

attribute [local instance 2000] Rep.hV2

variable {G : Type} [Group G]

theorem reprIco_zero : reprIco 0 = 0 := by
  simpa using reprIco_coe (q := 0) (by simp)

theorem charCocycle_one_right (χ : Additive G →+ AddCircle (1 : ℚ)) (x : G) :
    charCocycle χ (x, 1) = 0 := by
  unfold charCocycle
  rw [ofMul_one, map_zero, reprIco_zero, add_zero, Int.floor_eq_zero_iff]
  exact reprIco_mem _

theorem charCocycle_one_left (χ : Additive G →+ AddCircle (1 : ℚ)) (x : G) :
    charCocycle χ (1, x) = 0 := by
  unfold charCocycle
  rw [ofMul_one, map_zero, reprIco_zero, zero_add, Int.floor_eq_zero_iff]
  exact reprIco_mem _

variable [Fintype G]

theorem sum_charCocycle_cast (χ : Additive G →+ AddCircle (1 : ℚ)) (g : G) :
    ((∑ x, charCocycle χ (x, g) : ℤ) : ℚ) =
      Fintype.card G * reprIco (χ (Additive.ofMul g)) := by
  push_cast
  simp_rw [charCocycle_cast]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.sum_equiv (Equiv.mulRight g) (fun x => reprIco (χ (Additive.ofMul (x * g))))
      (fun x => reprIco (χ (Additive.ofMul x))) (fun x => rfl)]
  simp

variable {A : Rep ℤ G}

private theorem exists_carry_sub_mem_coboundaries₂ (χ : Additive G →+ AddCircle (1 : ℚ)) (g : G)
    (hgen : ∀ x, ∃ j : ℕ, g ^ j = x) (hg : ∑ x, charCocycle χ (x, g) = 1) (z : cocycles₂ A) :
    ∃ a : A, (∀ h, A.ρ h a = a) ∧
      (fun p => charCocycle χ p • a) - ⇑z ∈ coboundaries₂ A := by
  classical
  set m := Fintype.card G with hm
  set c := charCocycle χ with hcdef
  have hz := (mem_cocycles₂_iff z).1 z.2
  set a : A := ∑ x, z (x, g) with hadef
  have ha : ∀ h, A.ρ h a = a := by
    intro h
    have e : ∀ x, A.ρ h (z (x, g)) = z (h * x, g) + z (h, x) - z (h, x * g) := by
      intro x
      rw [(hz h x g)]
      abel
    rw [hadef, map_sum, Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib,
      Finset.sum_add_distrib,
      Fintype.sum_equiv (Equiv.mulLeft h) (fun x => z (h * x, g)) (fun x => z (x, g))
        (fun x => rfl),
      Fintype.sum_equiv (Equiv.mulRight g) (fun x => z (h, x * g)) (fun x => z (h, x))
        (fun x => rfl)]
    abel
  set φ : G → A := fun x => c (x, g) • a - z (x, g) with hφdef
  have hsum : ∑ x, c (x, g) • a = (∑ x, c (x, g)) • a := by
    let f : ℤ →+ A :=
      { toFun := fun n => n • a
        map_zero' := zero_zsmul a
        map_add' := fun i j => add_zsmul a i j }
    exact (map_sum f (fun x => c (x, g)) Finset.univ).symm
  have hφ : ∑ x, φ x = 0 := by
    rw [hφdef, Finset.sum_sub_distrib, hsum, hg, one_zsmul, hadef, sub_self]
  have hmem : ∀ x, x ∈ Subgroup.zpowers g := fun x => by
    obtain ⟨j, rfl⟩ := hgen x
    exact Subgroup.npow_mem_zpowers g j
  have hord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hmem, Nat.card_eq_fintype_card]
  have hsumpow : ∀ ψ : G → A, ∑ i ∈ Finset.range m, ψ (g ^ i) = ∑ x, ψ x := by
    intro ψ
    refine Finset.sum_nbij (fun i => g ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      rw [Finset.coe_range, ← hord] at hi hj
      exact pow_injOn_Iio_orderOf hi hj hij
    · intro x _
      obtain ⟨j, rfl⟩ := hgen x
      refine ⟨j % m, ?_, ?_⟩
      · rw [Finset.coe_range, Set.mem_Iio]
        exact Nat.mod_lt _ (Fintype.card_pos)
      · simp only
        rw [← hord, pow_mod_orderOf]
  set F : ℕ → A := fun j => z (1, 1) + ∑ i ∈ Finset.range j, φ (g ^ i) with hFdef
  have hFsucc : ∀ j, F (j + 1) = F j + φ (g ^ j) := by
    intro j
    simp only [hFdef, Finset.sum_range_succ, add_assoc]
  have hFper : ∀ j, F (j + m) = F j := by
    intro j
    have e : ∑ i ∈ Finset.range m, φ (g ^ (j + i)) = 0 := by
      have := hsumpow (fun x => φ (g ^ j * x))
      simp only [← pow_add] at this
      rw [this, Fintype.sum_equiv (Equiv.mulLeft (g ^ j)) (fun x => φ (g ^ j * x)) φ
        (fun x => rfl), hφ]
    simp only [hFdef, Finset.sum_range_add, e, add_zero]
  have hFmod : ∀ j, F j = F (j % m) := by
    have hk : ∀ k r, F (r + m * k) = F r := by
      intro k
      induction k with
      | zero => intro r; simp
      | succ k ih => intro r; rw [Nat.mul_succ, ← add_assoc, hFper, ih]
    intro j
    conv_lhs => rw [← Nat.mod_add_div j m]
    exact hk _ _
  set ind : G → ℕ := fun x => Classical.choose (hgen x) with hinddef
  have hind : ∀ x, g ^ ind x = x := fun x => Classical.choose_spec (hgen x)
  set f : G → A := fun x => F (ind x) with hfdef
  have hf : ∀ j, f (g ^ j) = F j := by
    intro j
    have e := hind (g ^ j)
    rw [pow_inj_mod, hord] at e
    simp only [hfdef]
    rw [hFmod (ind _), hFmod j, e]
  have hf1 : f 1 = z (1, 1) := by
    have := hf 0
    rw [pow_zero] at this
    rw [this]
    simp [hFdef]
  have hfg : f g = 0 := by
    have := hf 1
    rw [pow_one] at this
    rw [this, hFsucc, pow_zero, hFdef]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, hφdef, hcdef,
      charCocycle_one_left, zero_smul, cocycles₂_map_one_fst z g]
    abel
  have hfstep : ∀ x, f (x * g) = f x + φ x := by
    intro x
    obtain ⟨j, rfl⟩ := hgen x
    rw [← pow_succ, hf, hf, hFsucc]
  set z' : G × G → A := fun p => z p - (d₁₂ A).hom f p with hz'def
  have hz'g : ∀ x, z' (x, g) = c (x, g) • a := by
    intro x
    simp only [hz'def, d₁₂_hom_apply, hfg, map_zero, hfstep, hφdef]
    abel
  have hz'1 : ∀ x, z' (x, 1) = 0 := by
    intro x
    simp only [hz'def, d₁₂_hom_apply, hf1, mul_one, cocycles₂_map_one_snd z x]
    abel
  have hdf := (mem_cocycles₂_iff ((d₁₂ A).hom f)).1 (d₁₂_apply_mem_cocycles₂ f)
  have hz'coc : ∀ x y w, z' (x * y, w) + z' (x, y) = A.ρ x (z' (y, w)) + z' (x, y * w) := by
    intro x y w
    have h1 := hz x y w
    have h2 := hdf x y w
    simp only [hz'def, map_sub]
    rw [show z (x * y, w) - (d₁₂ A).hom f (x * y, w) + (z (x, y) - (d₁₂ A).hom f (x, y)) =
      (z (x * y, w) + z (x, y)) - ((d₁₂ A).hom f (x * y, w) + (d₁₂ A).hom f (x, y)) by abel,
      h1, h2]
    abel
  have hz'pow : ∀ j x, z' (x, g ^ j) = c (x, g ^ j) • a := by
    intro j
    induction j with
    | zero =>
      intro x
      rw [pow_zero, hz'1, hcdef, charCocycle_one_right, zero_smul]
    | succ j ih =>
      intro x
      have e1 := hz'coc x (g ^ j) g
      rw [hz'g, hz'g, ih, map_zsmul, ha] at e1
      have e2 := charCocycle_add_identity χ x (g ^ j) g
      rw [pow_succ]
      have e3 : c (x, g ^ j * g) = c (x * g ^ j, g) + c (x, g ^ j) - c (g ^ j, g) := by
        rw [hcdef]
        linarith
      rw [e3, sub_zsmul, add_zsmul, e1]
      abel
  refine ⟨a, ha, -f, ?_⟩
  funext p
  obtain ⟨x, y⟩ := p
  obtain ⟨j, rfl⟩ := hgen y
  have e := hz'pow j x
  simp only [hz'def] at e
  simp only [map_neg, Pi.neg_apply, Pi.sub_apply]
  rw [← e]
  abel


theorem finiteCharacterCup_surjective_of_generator_sum (χ : Additive G →+ AddCircle (1 : ℚ))
    (g : G) (hgen : ∀ x : G, ∃ j : ℕ, g ^ j = x) (hg : ∑ x, charCocycle χ (x, g) = 1) :
    Function.Surjective (finiteCharacterCup A χ) := by
  intro y
  induction y using H2_induction_on with
  | h z =>
    obtain ⟨a, ha, hc⟩ := exists_carry_sub_mem_coboundaries₂ χ g hgen hg z
    refine ⟨⟨a, ha⟩, ?_⟩
    change H2π A (characterCupCocycle A χ ⟨a, ha⟩) = H2π A z
    rw [H2π_eq_iff]
    exact hc

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteCharacterCup_surjective_of_generator_sum
