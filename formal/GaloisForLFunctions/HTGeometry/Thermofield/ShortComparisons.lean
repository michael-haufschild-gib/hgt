import GaloisForLFunctions.HTGeometry.Thermofield.BallSpectra

/-!
# Recovering an integer ratio from a finite set of comparisons

Testing both weak inequalities keeps ties. Denominators below N
therefore suffice for two fractions bounded in height by N. When
both denominators are N, a comparison at N−1 separates unequal
numerators.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

/-- All comparisons with a positive integer denominator up to K.
The zero denominator is harmless here. -/
def Cuts (K a b x y : ℕ) :=
  ∀ q ≤ K, ∀ p ≤ q,
    (q*a ≤ p*b ↔ q*x ≤ p*y) ∧ (p*b ≤ q*a ↔ p*y ≤ q*x)

theorem Cuts.flip {K a b x y : ℕ} (h : Cuts K a b x y) : Cuts K x y a b :=
  fun q hq p hp => ⟨(h q hq p hp).1.symm,(h q hq p hp).2.symm⟩

theorem Cuts.short {K a b x y : ℕ} (h : Cuts K a b x y) (ha : a ≤ b) (hb : b ≤ K) :
    a*y = x*b := by
  obtain ⟨l,r⟩ := h b hb a ha
  rw [mul_comm x]
  exact le_antisymm (r.mp (mul_comm a b).le) (l.mp (mul_comm b a).le)

private theorem last_denominator {a x : ℕ} (h : Cuts (N-1) a N x N)
    (hx : x < N) : x ≤ a := by
  by_contra! hax
  obtain ⟨hl,hr⟩ := h (N-1) le_rfl a (by omega)
  by_cases ha : a = 0
  · simp only [ha,mul_zero,zero_mul] at hl
    have := Nat.mul_pos (show 0 < N-1 by omega) (show 0 < x by omega)
    omega
  have hs : a*N = (N-1)*a + a := by
    rw [mul_comm (N-1) a,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ N by omega)]
  have hu := Nat.mul_le_mul_left (N-1) (show a+1 ≤ x by omega)
  rw [mul_add,mul_one] at hu
  have hn := hr.mpr (by omega)
  omega

theorem Cuts.ratio {a b x y : ℕ} (h : Cuts (N-1) a b x y)
    (ha : a < b) (hx : x < y) (hb : b ≤ N) (hy : y ≤ N) : a*y = x*b := by
  by_cases hp : b ≤ N-1
  · exact h.short ha.le hp
  by_cases hq : y ≤ N-1
  · exact (h.flip.short hx.le hq).symm
  obtain rfl := show b = N by omega
  obtain rfl := show y = b by omega
  rw [le_antisymm (last_denominator h.flip ha) (last_denominator h hx)]

/-- Endpoint ordering, for blocks of total length bounded by K. -/
def Tests (K : ℕ) (d e : ι → ι → ℕ) :=
  ∀ k i j m p, m+p ≤ K →
    (score d k i j m p i ≤ score d k i j m p j ↔
      score e k i j m p i ≤ score e k i j m p j)

theorem Tests.flip {K : ℕ} (h : Tests K d e) : Tests K e d :=
  fun k i j m p he => (h k i j m p he).symm

theorem Tests.compare (hd : Ultra d) (he : Ultra e)
    (h : Tests (2*N-2) d e) (hn : 2 ≤ N) (k i j : ι) :
    d k i ≤ d k j ↔ e k i ≤ e k j := by
  rw [← hd.equal_blocks,← he.equal_blocks]
  exact h _ _ _ _ _ (by omega)

theorem Ultra.long_side (h : Ultra d) (hx : d k i < d k j) : d i j = d k j := by
  have hl := h.2.2 k i j
  have hr := h.2.2 i k j
  rw [h.2.1 i k] at hr
  omega

theorem Tests.cuts (hd : Ultra d) (he : Ultra e)
    (h : Tests (2*N-2) d e) (hn : 2 ≤ N) (hx : d k i < d k j) :
    Cuts (N-1) (d k i) (d k j) (e k i) (e k j) := by
  have hy : e k i < e k j := lt_of_not_ge
    (fun e => hx.not_ge ((h.compare hd he hn k j i).mpr e))
  intro q hq p hp
  let m := 2*q-p
  have eq : m+p = 2*q := by unfold m;omega
  have le := h k i j m p (by omega)
  have ge := h k j i p m (by omega)
  rw [swap d,swap d k j i _ _ i,swap e,swap e k j i _ _ i] at ge
  rw [hd.ratio hx m p,he.ratio hy m p,eq,mul_assoc 2 q,mul_assoc 2 p,
    mul_assoc 2 q,mul_assoc 2 p] at le
  have yes : q*d k i ≤ p*d k j ↔ q*e k i ≤ p*e k j := by omega
  refine ⟨yes,?_⟩
  rw [hd.left,hd.right,he.left,he.right] at ge
  rw [hd.long_side hx,he.long_side hy,add_mul m p (d k j),add_mul m p (e k j),eq,mul_assoc 2 q,
    mul_assoc 2 q] at ge
  omega

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
