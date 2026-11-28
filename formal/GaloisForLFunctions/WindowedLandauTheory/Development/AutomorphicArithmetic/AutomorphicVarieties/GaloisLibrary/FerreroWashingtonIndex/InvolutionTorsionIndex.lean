import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-! Power-index bounds for a finite abelian group with conjugation.
The odd-primary minus torsion lies in the image of one minus
conjugation. At two the quotient of the minus subgroup controls
the extra index. -/

noncomputable section

namespace UpperTheory.V.FW

variable (C : Type*) [CommGroup C]

abbrev powR (l : ℕ) : Subgroup C := (powMonoidHom l : C →* C).range
abbrev torK (l : ℕ) : Subgroup C := (powMonoidHom l : C →* C).ker

variable {C}

abbrev difR (J : C →* C) : Subgroup C := (MonoidHom.id C / J).range
abbrev minK (J : C →* C) : Subgroup C := (J * MonoidHom.id C).ker

private theorem card_eq_card_ker_mul_card_range {G H : Type*} [Group G] [Group H]
    (f : G →* H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← f.ker.card_mul_index, Subgroup.index_ker]

variable [Finite C]

theorem powerIndex_eq_card_torsion (l : ℕ) : (powR C l).index = Nat.card (torK C l) := by
  have hp := (powR C l).card_mul_index
  have h := card_eq_card_ker_mul_card_range (powMonoidHom l : C →* C)
  have he : Nat.card (powR C l) * (powR C l).index =
      Nat.card (powR C l) * Nat.card (torK C l) := hp.trans (h.trans (mul_comm _ _))
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos he

theorem relIndex_power_le_card_torsion (l : ℕ) (B : Subgroup C) :
    (powR C l).relIndex B ≤ Nat.card (B ⊓ torK C l : Subgroup C) := by
  have hle : powR B l ≤ (powR C l).subgroupOf B := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(y : C), by simp⟩
  have hp : 0 < (powR B l).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hi := Nat.le_of_dvd hp (Subgroup.index_dvd_of_le hle)
  refine hi.trans ((powerIndex_eq_card_torsion (C := B) l).le.trans ?_)
  refine Nat.card_le_card_of_injective
    (fun x : torK B l => (⟨x.val.val, x.val.2, ?_⟩ : (B ⊓ torK C l : Subgroup C))) ?_
  · have hx : x.val ^ l = 1 := x.2
    change x.val.val ^ l = 1
    exact congrArg Subtype.val hx
  · intro x y h
    have e : x.val.val = y.val.val := congrArg (fun a : ↥(B ⊓ torK C l) => a.val) h
    exact Subtype.ext (Subtype.ext e)

theorem pOdd (l : ℕ) (J : C →* C) (hl : Odd l)
    (h : (powR C l ⊔ difR J).index ≤ l * Nat.card (minK J ⊓ torK C l : Subgroup C)) :
    (powR C l).index ≤ l * Nat.card (difR J ⊓ torK C l : Subgroup C) ^ 2 := by
  obtain ⟨k, hk⟩ := hl
  have hle : minK J ⊓ torK C l ≤ difR J ⊓ torK C l := by
    rintro x ⟨hx, hx'⟩
    refine ⟨⟨x ^ (k + 1), ?_⟩, hx'⟩
    have ha : J x * x = 1 := hx
    have hb : x ^ l = 1 := hx'
    have hc : J x = x⁻¹ := eq_inv_of_mul_eq_one_left ha
    change x ^ (k + 1) / J (x ^ (k + 1)) = x
    rw [map_pow, hc, inv_pow, div_inv_eq_mul, ← pow_add,
      show k + 1 + (k + 1) = l + 1 by omega, pow_succ, hb, one_mul]
  have hc := Subgroup.card_le_of_le hle
  have hi := Subgroup.relIndex_mul_index (le_sup_left : powR C l ≤ powR C l ⊔ difR J)
  rw [Subgroup.relIndex_sup_left] at hi
  calc
    (powR C l).index = (powR C l).relIndex (difR J) * (powR C l ⊔ difR J).index := hi.symm
    _ ≤ Nat.card (difR J ⊓ torK C l : Subgroup C) *
        (l * Nat.card (difR J ⊓ torK C l : Subgroup C)) :=
      Nat.mul_le_mul (relIndex_power_le_card_torsion l (difR J)) (h.trans (Nat.mul_le_mul_left _ hc))
    _ = _ := by ring

theorem pTwo (J : C →* C) :
    (powR C 2).index ≤ ((difR J).relIndex (minK J) * Nat.card (difR J ⊓ torK C 2 : Subgroup C)) ^ 2 := by
  let T := torK C 2
  let D := difR J
  let K := minK J
  let g : T →* C := (MonoidHom.id C / J).comp T.subtype
  have hR : Nat.card g.range ≤ Nat.card (D ⊓ T : Subgroup C) := by
    apply Subgroup.card_le_of_le
    rintro _ ⟨x, rfl⟩
    have hx : x.val ^ 2 = 1 := x.2
    refine ⟨⟨x.val, rfl⟩, ?_⟩
    change (x.val / J x.val) ^ 2 = 1
    rw [div_pow, ← map_pow, hx, map_one, div_one]
  have hK : Nat.card g.ker ≤ Nat.card (K ⊓ T : Subgroup C) := by
    refine Nat.card_le_card_of_injective (fun x => (⟨x.val.val, ?_, x.val.2⟩ : (K ⊓ T : Subgroup C))) ?_
    · have h : x.val.val / J x.val.val = 1 := x.2
      have hx : x.val.val ^ 2 = 1 := x.val.2
      change J x.val.val * x.val.val = 1
      rw [(div_eq_one.mp h).symm, ← pow_two, hx]
    · intro x y h
      have e : x.val.val = y.val.val := congrArg (fun a : ↥(K ⊓ T) => a.val) h
      exact Subtype.ext (Subtype.ext e)
  let incl : (K ⊓ T : Subgroup C) →* K := Subgroup.inclusion inf_le_left
  let q : (K ⊓ T : Subgroup C) →* K ⧸ D.subgroupOf K :=
    (QuotientGroup.mk' (D.subgroupOf K)).comp incl
  have hqR : Nat.card q.range ≤ D.relIndex K := Subgroup.card_le_card_group _
  have hqK : Nat.card q.ker ≤ Nat.card (D ⊓ T : Subgroup C) := by
    refine Nat.card_le_card_of_injective (fun x =>
      (⟨x.val.val, ?_, (Subgroup.mem_inf.mp x.val.2).2⟩ : (D ⊓ T : Subgroup C))) ?_
    · have hx : q x.val = 1 := MonoidHom.mem_ker.mp x.2
      change (incl x.val : K ⧸ D.subgroupOf K) = 1 at hx
      exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (incl x.val)).mp hx)
    · intro x y h
      have e : x.val.val = y.val.val := congrArg (fun a : ↥(D ⊓ T) => a.val) h
      exact Subtype.ext (Subtype.ext e)
  rw [powerIndex_eq_card_torsion]
  change Nat.card T ≤ (D.relIndex K * Nat.card (D ⊓ T : Subgroup C)) ^ 2
  let r := D.relIndex K
  let d := Nat.card (D ⊓ T : Subgroup C)
  have ht : Nat.card T ≤ (r * d) * d := by
    rw [card_eq_card_ker_mul_card_range g]
    apply Nat.mul_le_mul _ hR
    exact hK.trans ((card_eq_card_ker_mul_card_range q).le.trans
      ((Nat.mul_le_mul hqK hqR).trans_eq (mul_comm _ _)))
  refine ht.trans ?_
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  · rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left d hr)

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.pOdd
#print axioms UpperTheory.V.FW.pTwo
