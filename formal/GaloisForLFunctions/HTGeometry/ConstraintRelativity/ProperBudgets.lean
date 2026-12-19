import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Hidden feasibility and the size of a family of alternatives

A vector of budgets is feasible if it dominates one column of a table.
For d budgets, a hidden failure of feasibility, with every proper part
feasible, needs at least d columns. If two tables agree as multisets on
every proper subset of rows, yet differ in feasibility, they need at least
2^(d−1) columns each. Thresholding at the distinguishing budgets gives
a binary trade. Its signed counts alternate exactly, and at equality
every binary pattern occurs exactly once across the two tables.
Each row then has only two distinct values even before thresholding.

The second bound is the minimum-volume phenomenon for trades applied to
the budget tests. Both bounds are attained using just the costs 1 and 2.
-/

namespace HTGeometry.ConstraintRelativity.Budgets
noncomputable section

variable {ι σ : Type*} {p q : σ → ι → ℕ} {n : σ → ℕ}

def Meets (p : σ → ι → ℕ) (n : σ → ℕ) := ∃ i, ∀ s, p s i ≤ n s

def Except (p : σ → ι → ℕ) (n : σ → ℕ) (a : σ) :=
  ∃ i, ∀ s, s ≠ a → p s i ≤ n s

/-- Equality of every proper multiset, allowing the permissible relabelling
of columns to depend on the omitted row. -/
def Marginals (p q : σ → ι → ℕ) :=
  ∀ a : σ, ∃ e : Equiv.Perm ι, ∀ s, s ≠ a → ∀ i, p s i = q s (e i)

theorem Marginals.except_iff (h : Marginals p q) (a : σ) (n : σ → ℕ) :
    Except p n a ↔ Except q n a := by
  obtain ⟨e,he⟩ := h a
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,fun s hs => by rw [← he s hs]; exact hi s hs⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,fun s hs => by rw [he s hs,e.apply_symm_apply]; exact hi s hs⟩

theorem linear_bound [Fintype ι] [Fintype σ]
    (h : ∀ a, Except p n a) (hb : ¬ Meets p n) :
    Fintype.card σ ≤ Fintype.card ι := by
  choose i hi using h
  apply Fintype.card_le_of_injective i
  intro a b he
  by_contra hab
  apply hb
  refine ⟨i a,fun s => ?_⟩
  by_cases h : s = a
  · rw [h,he]
    exact hi b a hab
  · exact hi a s h

/-- A simple obstruction with one alternative for each omitted budget. -/
def one_failure [DecidableEq σ] (s i : σ) : ℕ := if s = i then 2 else 1

theorem linear_sharp [DecidableEq σ] (a : σ) (n : σ → ℕ) :
    (Except one_failure n a ↔ Except (fun _ _ : σ => 1) n a) ∧
    ¬ Meets (one_failure (σ := σ)) (fun _ => 1) := by
  constructor
  · constructor
    · rintro ⟨i,hi⟩
      refine ⟨i,fun s hs => ?_⟩
      change 1 ≤ n s
      have := hi s hs
      unfold one_failure at this
      split at this <;> omega
    · rintro ⟨i,hi⟩
      exact ⟨a,fun s hs => by rw [one_failure,if_neg hs]; exact hi s hs⟩
  · rintro ⟨i,hi⟩
    have := hi i
    simp [one_failure] at this

variable [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- The set of failed tests of one alternative. -/
def failures (p : σ → ι → ℕ) (n : σ → ℕ) (i : ι) :=
  Finset.univ.filter fun s => n s < p s i

/-- Integer multiplicity of a prescribed failure pattern. -/
def count (p : σ → ι → ℕ) (n : σ → ℕ) (F : Finset σ) : ℤ :=
  ∑ i, if failures p n i = F then 1 else 0

omit [Fintype ι] [DecidableEq σ] in
theorem none_failed (p : σ → ι → ℕ) (n : σ → ℕ) (i : ι) :
    failures p n i = ∅ ↔ ∀ s, p s i ≤ n s := by
  simp [failures,Finset.ext_iff]

theorem count_pos (F : Finset σ) :
    0 < count p n F ↔ ∃ i, failures p n i = F := by
  constructor
  · intro h
    by_contra hn
    have hz : count p n F = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg fun e => hn ⟨i,e⟩
    omega
  · rintro ⟨i,hi⟩
    exact Finset.sum_pos' (fun _ _ => by split <;> omega)
      ⟨i,Finset.mem_univ _,by rw [if_pos hi]; exact zero_lt_one⟩

omit [Fintype ι] [Fintype σ] in
private theorem two_choices {a : σ} {F : Finset σ} (ha : a ∉ F) (G : Finset σ) :
    (if G = F then (1:ℤ) else 0) + (if G = insert a F then 1 else 0) =
      if G.erase a = F then 1 else 0 := by
  by_cases h : a ∈ G
  · have ne : G ≠ F := fun e => ha (e ▸ h)
    have e : G = insert a F ↔ G.erase a = F := by
      constructor
      · intro eq; rw [eq,Finset.erase_insert ha]
      · intro eq; rw [← eq,Finset.insert_erase h]
    simp only [if_neg ne,zero_add,e]
  · have ne : G ≠ insert a F := fun e => h (e.symm ▸ Finset.mem_insert_self a F)
    rw [if_neg ne,add_zero,Finset.erase_eq_of_notMem h]

private theorem add_counts (p : σ → ι → ℕ) (n : σ → ℕ)
    {a : σ} {F : Finset σ} (ha : a ∉ F) :
    count p n F + count p n (insert a F) =
      ∑ i, if (failures p n i).erase a = F then (1:ℤ) else 0 := by
  rw [count,count,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => two_choices ha _

theorem Marginals.edge (h : Marginals p q) (n : σ → ℕ)
    {a : σ} {F : Finset σ} (ha : a ∉ F) :
    count p n F + count p n (insert a F) = count q n F + count q n (insert a F) := by
  rw [add_counts p n ha,add_counts q n ha]
  obtain ⟨e,he⟩ := h a
  rw [← Equiv.sum_comp e (fun i => if (failures q n i).erase a = F then (1:ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (failures p n i).erase a = (failures q n (e i)).erase a := by
    ext s
    by_cases h : s = a
    · simp [h]
    · simp [failures,h,he s h]
  rw [eq]

/-- Every signed count is forced by the difference on the successful
pattern, with sign determined by the parity of the number of failures. -/
theorem Marginals.contrast (h : Marginals p q) (n : σ → ℕ) (F : Finset σ) :
    count p n F - count q n F =
      (-1 : ℤ)^F.card * (count p n ∅ - count q n ∅) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.card_empty,pow_zero,one_mul]
  | @insert a F ha ih =>
    rw [Finset.card_insert_of_notMem ha,pow_succ',mul_assoc,← ih,neg_one_mul]
    have := h.edge n ha
    omega

def patterns (p q : σ → ι → ℕ) (n : σ → ℕ) : ι ⊕ ι → Finset σ :=
  Sum.elim (failures p n) (failures q n)

/-- A change in a single budget decision forces every threshold pattern
to appear in at least one table. -/
theorem Marginals.all_patterns (h : Marginals p q) (hp : Meets p n) (hq : ¬ Meets q n) :
    Function.Surjective (patterns p q n) := by
  have he : count p n ∅ ≠ count q n ∅ := by
    intro e
    have hh := count_pos (p := p) (n := n) ∅
    simp only [none_failed] at hh
    have hg := count_pos (p := q) (n := n) ∅
    simp only [none_failed] at hg
    exact hq (hg.mp (e ▸ hh.mpr hp))
  intro F
  by_contra hh
  have hz : count p n F = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg fun e => hh ⟨.inl i,e⟩
  have hy : count q n F = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg fun e => hh ⟨.inr i,e⟩
  have hd := h.contrast n F
  rw [hz,hy,sub_zero] at hd
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr he) hd.symm

/-- Sharp lower bound on the number of alternatives needed on each side. -/
theorem Marginals.size [Nonempty σ] (h : Marginals p q) (hp : Meets p n)
    (hq : ¬ Meets q n) : 2 ^ (Fintype.card σ - 1) ≤ Fintype.card ι := by
  have hle := Fintype.card_le_of_surjective _ (h.all_patterns hp hq)
  rw [Fintype.card_finset,Fintype.card_sum,
    ← Nat.pow_pred_mul (x := 2) (Fintype.card_pos (α := σ))] at hle
  omega

/-- At the minimum size no threshold pattern can be repeated. -/
theorem Marginals.rigidity [Nonempty σ] (h : Marginals p q) (hp : Meets p n)
    (hq : ¬ Meets q n) (he : Fintype.card ι = 2 ^ (Fintype.card σ - 1)) :
    Function.Bijective (patterns p q n) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h.all_patterns hp hq,?_⟩
  rw [Fintype.card_sum,Fintype.card_finset,he,
    ← Nat.pow_pred_mul (x := 2) (Fintype.card_pos (α := σ))]
  omega

/-- Read the raw value, before thresholding, in the disjoint union. -/
def entry (p q : σ → ι → ℕ) (s : σ) : ι ⊕ ι → ℕ := Sum.elim (p s) (q s)

omit [Fintype ι] [DecidableEq σ] in
theorem mem_pattern (p q : σ → ι → ℕ) (n : σ → ℕ) (s : σ) (x : ι ⊕ ι) :
    s ∈ patterns p q n x ↔ n s < entry p q s x := by
  cases x <;> simp [patterns,entry,failures]

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem Marginals.neighbor (h : Marginals p q) (a : σ) (x : ι ⊕ ι) :
    ∃ y, y ≠ x ∧ ∀ s, s ≠ a → entry p q s x = entry p q s y := by
  obtain ⟨e,he⟩ := h a
  cases x with
  | inl i => exact ⟨.inr (e i),Sum.inr_ne_inl,fun s hs => he s hs i⟩
  | inr i =>
    refine ⟨.inl (e.symm i),Sum.inl_ne_inr,fun s hs => ?_⟩
    rw [entry,Sum.elim_inl,Sum.elim_inr,he s hs,e.apply_symm_apply]

omit [Fintype ι] in
/-- At equality an edge of the cube preserves the entire tuple of
unmodified entries, not only its threshold pattern. -/
theorem Marginals.preserve (h : Marginals p q)
    (inj : Function.Injective (patterns p q n)) {s a : σ} (hs : s ≠ a)
    (x y : ι ⊕ ι) (hx : a ∈ patterns p q n x)
    (hy : patterns p q n y = (patterns p q n x).erase a) :
    entry p q s x = entry p q s y := by
  obtain ⟨z,hz,he⟩ := h.neighbor a x
  have agree (t : σ) (ht : t ≠ a) : t ∈ patterns p q n x ↔ t ∈ patterns p q n z := by
    rw [mem_pattern,mem_pattern,he t ht]
  have ha : a ∉ patterns p q n z := by
    intro hza
    apply hz
    apply inj
    ext t
    by_cases ht : t = a
    · simp [ht,hza,hx]
    · exact (agree t ht).symm
  have ez : y = z := by
    apply inj
    rw [hy]
    ext t
    by_cases ht : t = a
    · simp [ht,ha]
    · rw [Finset.mem_erase, and_iff_right ht,agree t ht]
  rw [ez,he s hs]


omit [Fintype ι] in
private theorem Marginals.collapse (h : Marginals p q)
    (bij : Function.Bijective (patterns p q n)) (s : σ) (F : Finset σ)
    (x y : ι ⊕ ι) (hs : s ∉ F) (hx : patterns p q n x = F ∪ patterns p q n y) :
    entry p q s x = entry p q s y := by
  induction F using Finset.induction_on generalizing x with
  | empty => rw [bij.1 (by simpa using hx : patterns p q n x = patterns p q n y)]
  | @insert a F ha ih =>
    have hsa : s ≠ a ∧ s ∉ F := by simpa using hs
    rw [Finset.insert_union] at hx
    by_cases he : a ∈ F ∪ patterns p q n y
    · rw [Finset.insert_eq_of_mem he] at hx
      exact ih x hsa.2 hx
    obtain ⟨z,hz⟩ := bij.2 (F ∪ patterns p q n y)
    rw [h.preserve bij.1 hsa.1 x z (by simp [hx]) (by rw [hx,Finset.erase_insert he,hz])]
    exact ih z hsa.2 hz

/-- At the least size each row has exactly two raw costs across both
tables. The two sides of the threshold specify them completely. -/
theorem Marginals.two_values [Nonempty σ] (h : Marginals p q) (hp : Meets p n)
    (hq : ¬ Meets q n) (he : Fintype.card ι = 2 ^ (Fintype.card σ - 1)) (s : σ) :
    ∃ l r : ℕ, l ≤ n s ∧ n s < r ∧
      ∀ x, entry p q s x = if s ∈ patterns p q n x then r else l := by
  have b := h.rigidity hp hq he
  obtain ⟨u,hu⟩ := b.2 ∅
  obtain ⟨v,hv⟩ := b.2 {s}
  refine ⟨entry p q s u,entry p q s v,?_,?_,fun x => ?_⟩
  · rw [← not_lt,← mem_pattern,hu]
    exact Finset.notMem_empty _
  · rw [← mem_pattern,hv]
    exact Finset.mem_singleton_self _
  · split
    · rename_i hx
      apply h.collapse b s ((patterns p q n x).erase s) x v (Finset.notMem_erase _ _)
      rw [hv,Finset.union_comm,Finset.singleton_union,Finset.insert_erase hx]
    · rename_i hx
      apply h.collapse b s (patterns p q n x) x u hx
      rw [hu,Finset.union_empty]


variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- One coordinate for each freely chosen bit and one parity check. -/
def parity (a : ZMod 2) : Option τ → (τ → ZMod 2) → ℕ
  | none, x => if ∑ j, x j = a then 1 else 2
  | some j, x => if x j = 0 then 1 else 2

theorem parity_marginals (a b : ZMod 2) :
    Marginals (parity (τ := τ) a) (parity b) := by
  rintro (_ | i)
  · refine ⟨Equiv.refl _,?_⟩
    rintro (_ | j) h x
    · exact (h rfl).elim
    · rfl
  · refine ⟨Equiv.addRight (Pi.single i (b-a)),?_⟩
    rintro (_ | j) h x
    · have eq : ∑ j, x j + (b-a) = b ↔ ∑ j, x j = a := by
        rw [← eq_sub_iff_add_eq,sub_sub_cancel]
      change parity a none x = parity b none (x + Pi.single i (b-a))
      simp only [parity,Pi.add_apply,Finset.sum_add_distrib,
        Finset.sum_pi_single',Finset.mem_univ,if_true,eq]
    · have hji : j ≠ i := fun e => h (congrArg some e)
      simp [parity,Pi.single_eq_of_ne hji]

omit [DecidableEq τ] in
theorem parity_meets (a : ZMod 2) :
    Meets (parity (τ := τ) a) (fun _ => 1) ↔ a = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    have hx0 : ∀ i, x i = 0 := fun i => by
      by_contra hi
      simpa [parity,hi] using hx (some i)
    by_contra ha
    simpa [parity,hx0,Ne.symm ha] using hx none
  · rintro rfl
    exact ⟨0,fun s => by cases s <;> simp [parity]⟩

theorem parity_size :
    Fintype.card (τ → ZMod 2) = 2 ^ (Fintype.card (Option τ) - 1) := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_option,Nat.add_sub_cancel]

end
end HTGeometry.ConstraintRelativity.Budgets
