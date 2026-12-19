import GaloisForLFunctions.HTGeometry.UniformObservations.Cuts
import GaloisForLFunctions.HTGeometry.UniformObservations.Exchange

/-!
# Prime factors as the labels of maximal flags

Measure a cover by asking which quotient size occurs when a cell of the
coarser observation is resolved into cells of the finer one. Its being a
prime is a consequence of the absence of an intermediate observation.
Two distinct covers fit into a square below any common upper endpoint.
The exchange argument proves uniqueness without a factorization theorem.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Shape

variable {X : Type*} [Fintype X] [Nonempty X] {q r s t : Shape X} {a b : ℕ}

/-- The number of fine answers per coarse cell on one irreducible step. -/
def Jump (q r : Shape X) (a : ℕ) : Prop :=
  q ⋖ r ∧ Index q r a

theorem le_iff (q r : Shape X) : q ≤ r ↔ q.width ∣ r.width := by
  change q.Refines r ↔ ∃ a, r.width = q.width * a
  simp only [index_exists, index_iff, eq_comm]

theorem jump_iff : Jump q r a ↔ a.Prime ∧ q.width * a = r.width := by
  rw [Jump, index_iff, covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨⟨lt, cover⟩, eq⟩
    have pos : 0 < a := Nat.pos_of_mul_pos_left (eq.symm ▸ r.uniform.pos)
    have ne : a ≠ 1 := by
      intro e
      rw [e, mul_one] at eq
      exact lt.ne (width_injective eq)
    refine ⟨Nat.prime_def.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne pos (Ne.symm ne)), ?_⟩, eq⟩
    intro m hm
    have d : q.width * m ∣ r.width := by rw [← eq]; exact Nat.mul_dvd_mul_left _ hm
    obtain ⟨v, hv⟩ := cut_exists (dvd_trans d r.uniform.dvd_card)
    have l : q ≤ v := (q.le_iff v).mpr ⟨m, hv⟩
    have u : v ≤ r := (v.le_iff r).mpr (hv.symm ▸ d)
    rcases cover v l u with e | e <;> subst v
    · exact Or.inl ((Nat.mul_eq_left q.uniform.pos.ne').mp hv.symm)
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left q.uniform.pos (hv.symm.trans eq.symm))
  · rintro ⟨p, eq⟩
    have lt : q < r := by
      apply lt_of_le_of_ne ((q.le_iff r).mpr ⟨a, eq.symm⟩)
      rintro rfl
      exact p.ne_one ((Nat.mul_eq_left q.uniform.pos.ne').mp eq)
    refine ⟨⟨lt, fun v l u => ?_⟩, eq⟩
    obtain ⟨m, hm⟩ := (q.le_iff v).mp l
    have d := (v.le_iff r).mp u
    rw [hm, ← eq] at d
    rcases p.eq_one_or_self_of_dvd m (Nat.dvd_of_mul_dvd_mul_left q.uniform.pos d) with h | h
    · exact Or.inl (width_injective (by rw [hm, h, mul_one]))
    · exact Or.inr (width_injective (by rw [hm, h, eq]))

theorem rising : Exchange.Rising (Jump (X := X)) :=
  fun _ _ _ h => h.1.lt

theorem progress : Exchange.Progress (Jump (X := X)) := by
  intro q r lt
  obtain ⟨m, hm⟩ := (q.le_iff r).mp lt.le
  have ne : m ≠ 1 := by
    intro e
    rw [e, mul_one] at hm
    exact lt.ne (width_injective hm.symm)
  obtain ⟨a, pa, da⟩ := Nat.exists_prime_and_dvd ne
  have d : q.width * a ∣ r.width := by rw [hm]; exact Nat.mul_dvd_mul_left _ da
  obtain ⟨s, hs⟩ := cut_exists (dvd_trans d r.uniform.dvd_card)
  exact ⟨s, a, jump_iff.mpr ⟨pa, hs.symm⟩, (s.le_iff r).mpr (hs.symm ▸ d)⟩

/-- A pair of different first losses can be made in either order. -/
theorem diamond : Exchange.Diamond (Jump (X := X)) := by
  intro q r s t a b qr qs rt st
  obtain ⟨pa, ea⟩ := jump_iff.mp qr
  obtain ⟨pb, eb⟩ := jump_iff.mp qs
  by_cases ab : a = b
  · exact Or.inl ⟨width_injective (by rw [← ea, ← eb, ab]), ab⟩
  obtain ⟨k, hk⟩ := (q.le_iff t).mp (le_trans (rising qr).le rt)
  have da := (r.le_iff t).mp rt
  have db := (s.le_iff t).mp st
  rw [← ea, hk, Nat.mul_dvd_mul_iff_left q.uniform.pos] at da
  rw [← eb, hk, Nat.mul_dvd_mul_iff_left q.uniform.pos] at db
  have d : q.width * a * b ∣ t.width := by
    rw [mul_assoc, hk]
    exact Nat.mul_dvd_mul_left _ (((Nat.coprime_primes pa pb).mpr ab).mul_dvd_of_dvd_of_dvd da db)
  obtain ⟨v, hv⟩ := cut_exists (dvd_trans d t.uniform.dvd_card)
  exact Or.inr ⟨v, (v.le_iff t).mpr (hv.symm ▸ d),
    jump_iff.mpr ⟨pb, by rw [← ea, hv]⟩,
    jump_iff.mpr ⟨pa, by rw [← eb, hv, Nat.mul_right_comm]⟩⟩

abbrev Flag (q r : Shape X) (l : List ℕ) := Exchange.Route Jump q r l

theorem flags {l k : List ℕ} (p : Flag q r l) (h : Flag q r k) : l.Perm k :=
  Exchange.route_perm rising progress diamond p h

theorem flag_exists (h : q ≤ r) : ∃ l, Flag q r l :=
  Exchange.reachable rising progress h

/-- Read the measured labels arithmetically only after the exchange argument. -/
theorem flag_iff (q r : Shape X) (l : List ℕ) :
    Flag q r l ↔ (∀ a ∈ l, Nat.Prime a) ∧ q.width * l.prod = r.width := by
  induction l generalizing q with
  | nil =>
    simp only [Flag, Exchange.Route, List.prod_nil, mul_one, List.not_mem_nil,
      false_implies, implies_true, true_and]
    exact ⟨fun e => congrArg width e, fun e => width_injective e⟩
  | cons a l ih =>
    rw [List.forall_mem_cons, List.prod_cons, ← mul_assoc]
    constructor
    · rintro ⟨s, e, rest⟩
      obtain ⟨p, eq⟩ := jump_iff.mp e
      obtain ⟨ps, he⟩ := (ih s).mp rest
      exact ⟨⟨p, ps⟩, by rw [eq, he]⟩
    · rintro ⟨⟨p, ps⟩, h⟩
      obtain ⟨s, hs⟩ := cut_exists (dvd_trans (show q.width * a ∣ r.width from
        ⟨l.prod, h.symm⟩) r.uniform.dvd_card)
      exact ⟨s, jump_iff.mpr ⟨p, hs.symm⟩, (ih s).mpr ⟨ps, by rw [hs, h]⟩⟩

/-- Every interval has exactly one multiset of jumps and realizes all its orderings. -/
theorem all_orderings (h : q ≤ r) :
    ∃ l, Flag q r l ∧ ∀ k, Flag q r k ↔ l.Perm k := by
  obtain ⟨l, hl⟩ := flag_exists h
  refine ⟨l, hl, fun k => ⟨flags hl, fun p => ?_⟩⟩
  obtain ⟨pr, eq⟩ := (flag_iff q r l).mp hl
  exact (flag_iff q r k).mpr ⟨fun a ha => pr a (p.mem_iff.mpr ha), by rw [← p.prod_eq, eq]⟩

/-- Arithmetic factorization follows by taking the full interval. -/
theorem factorization (X : Type*) [Fintype X] [Nonempty X] :
    ∃ l : List ℕ, ∀ k : List ℕ, (∀ a ∈ k, Nat.Prime a) ∧ k.prod = Fintype.card X ↔
      l.Perm k := by
  obtain ⟨q, hq⟩ := cut_exists (one_dvd (Fintype.card X))
  obtain ⟨r, hr⟩ := cut_exists (dvd_refl (Fintype.card X))
  obtain ⟨l, _, h⟩ := all_orderings (q := q) (r := r)
    ((q.le_iff r).mpr (by rw [hq]; exact one_dvd _))
  refine ⟨l, fun k => ?_⟩
  rw [← h k, flag_iff, hq, one_mul, hr]

#print axioms jump_iff
#print axioms diamond
#print axioms flags
#print axioms all_orderings
#print axioms factorization

end GaloisForLFunctions.HTGeometry.UniformObservations.Shape
