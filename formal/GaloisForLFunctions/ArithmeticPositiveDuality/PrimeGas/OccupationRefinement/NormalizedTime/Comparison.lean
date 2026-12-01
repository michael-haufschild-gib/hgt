import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Survival

/-! # Comparing one normalized survival interval with two successive intervals -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime

/-- Three competing loss terms appear when multiplying two survival odds.
Their fractions are positive and sum to one, giving a strict exponent test. -/
private theorem three_parts {x y : ℝ} (hx : 0<x) (hy : 0<y) (a : ℝ) :
    let D := x+y+x*y
    let cut := (1/(1+x^a))*(1/(1+y^a))
    let pooled := 1/(1+D^a)
    (a<1 → cut<pooled) ∧ (a=1 → cut=pooled) ∧ (1<a → pooled<cut) := by
  let D := x+y+x*y
  have hd : 0<D := add_pos (add_pos hx hy) (mul_pos hx hy)
  let F := fun u : ℝ => (x/D)^u+(y/D)^u+((x*y)/D)^u
  have share {z : ℝ} (hz : 0<z) (h : z<D) : StrictAnti (fun u : ℝ => (z/D)^u) :=
    Real.strictAnti_rpow_of_base_lt_one (div_pos hz hd) ((div_lt_one hd).mpr h)
  have dec : StrictAnti F := by
    intro l r lt
    exact add_lt_add (add_lt_add (share hx (by dsimp [D]; linarith only [hy,mul_pos hx hy]) lt)
      (share hy (by dsimp [D]; linarith only [hx,mul_pos hx hy]) lt))
      (share (mul_pos hx hy) (by dsimp [D]; linarith only [hx,hy]) lt)
  have one : F 1=1 := by
    dsimp only [F]
    rw [Real.rpow_one,Real.rpow_one,Real.rpow_one,←add_div,←add_div,div_self hd.ne']
  let B := (1+x^a)*(1+y^a)
  let C := 1+D^a
  have pd := Real.rpow_pos_of_pos hd a
  have pb : 0<B := mul_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hx a))
    (add_pos zero_lt_one (Real.rpow_pos_of_pos hy a))
  have pc : 0<C := add_pos zero_lt_one pd
  have diff : B-C = (F a-1)*D^a := by
    dsimp only [B,C,F]
    rw [Real.div_rpow hx.le hd.le,Real.div_rpow hy.le hd.le,
      Real.div_rpow (mul_pos hx hy).le hd.le,Real.mul_rpow hx.le hy.le]
    field_simp [pd.ne'] <;> ring
  change (a<1 → _ < 1/C) ∧ (a=1 → _ = 1/C) ∧ (1<a → 1/C < _)
  have prod : (1/(1+x^a))*(1/(1+y^a))=1/B := by rw [div_mul_div_comm,one_mul]
  rw [prod]
  constructor
  · intro h
    have sign := dec h
    rw [one] at sign
    have gap : 0<B-C := diff.symm ▸ mul_pos (sub_pos.mpr sign) pd
    exact (div_lt_div_iff₀ pb pc).mpr (by simpa only [one_mul] using sub_pos.mp gap)
  constructor
  · intro h
    have zero : B-C=0 := by rw [diff,h,one,sub_self,zero_mul]
    rw [sub_eq_zero.mp zero]
  · intro h
    have sign := dec h
    rw [one] at sign
    have gap : B-C<0 := diff.symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr sign) pd
    exact (div_lt_div_iff₀ pc pb).mpr (by simpa only [one_mul] using sub_neg.mp gap)

open ModeCapacities CoassociativeSplitting

private theorem strict_test {a b x y : ℝ} (lo : a<b → x<y) (eqn : a=b → x=y) (hi : b<a → y<x) :
    (x<y ↔ a<b) ∧ (x=y ↔ a=b) ∧ (y<x ↔ b<a) := by
  constructor
  · refine ⟨fun h => lt_of_not_ge (fun ge => ?_),lo⟩
    exact ge.lt_or_eq.elim (fun ne => (hi ne).not_gt h) (fun same => h.ne (eqn same.symm))
  constructor
  · refine ⟨fun h => ?_,eqn⟩
    exact le_antisymm (le_of_not_gt (fun ne => (hi ne).ne h.symm))
      (le_of_not_gt (fun ne => (lo ne).ne h))
  · refine ⟨fun h => lt_of_not_ge (fun ge => ?_),hi⟩
    exact ge.lt_or_eq.elim (fun ne => (lo ne).not_gt h) (fun same => h.ne (eqn same).symm)

def joined (t r : Duration) : Duration :=
  ⟨t.val+r.val,show 0<t.val+r.val from add_pos t.property r.property⟩

/-- Isometric normalization is allowed independently on the three kernels.
For every prime and positive pair of durations the probabilities themselves
detect both sides of the critical line. -/
theorem calibrated_time (s : ℂ) (p : Nat.Primes) (t r : Duration) {g h k : ℕ+ → ℂ}
    (it : isometric (gained g (raw s t.val))) (ir : isometric (gained h (raw s r.val)))
    (ic : isometric (gained k (raw s (joined t r).val))) :
    let two := survival s g p t * survival s h p r
    let pooled := survival s k p (joined t r)
    (two<pooled ↔ s.re<1/2) ∧ (two=pooled ↔ s.re=1/2) ∧ (pooled<two ↔ 1/2<s.re) := by
  dsimp only
  rw [survival_eq s p t it,survival_eq s p r ir,survival_eq s p (joined t r) ic]
  change (_ < 1/(1+(odds p (t.val+r.val))^(2*s.re)) ↔ _) ∧ _ ∧ _
  simp only [joined,odds_add]
  obtain ⟨lo,eqn,hi⟩ := three_parts (odds_pos p t) (odds_pos p r) (2*s.re)
  exact strict_test (fun h => lo (by linarith only [h])) (fun h => eqn (by linarith only [h]))
    (fun h => hi (by linarith only [h]))

#print axioms calibrated_time

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime
