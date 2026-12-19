import GaloisForLFunctions.HTGeometry.Thermofield.SpectralAlignment
import GaloisForLFunctions.HTGeometry.Thermofield.ThermalProfiles

/-!
# Two background spectra suffice to hide a disagreement of every arity

The two background rows partition the excited states. The moving row
is one of two interior points on their segment. The other rows encode
individual bits. Removing any single budget label permits matching all
remaining budget rows by one permutation. The chart for the full family
agrees without a permutation on every tensor power. One linear detector
meets the common budgets on exactly one side.

The backgrounds are included in the leading chart. They are not among
the rows that must be matched after a deletion.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
open _root_.HTGeometry.ConstraintRelativity.Budgets
open Tomography
noncomputable section
namespace Segment

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- The two endpoints are fixed, as are all the rows indexed by τ. -/
def table (x y : ι → ℕ) (p : Option τ → ι → ℕ) : Bool ⊕ Option τ → ι → ℕ
  | .inl false => x
  | .inl true => y
  | .inr a => p a

variable {x y : ι → ℕ} {p q : Option τ → ι → ℕ}
    {n : ℕ} (u v : Fin n → Option ι)

def blend (x y : ι → ℕ) (p : Option τ → ι → ℕ) :=
  ∀ i, 3 * p none i = 2 * x i + y i

def readings (x y : ι → ℕ) (p : Option τ → ι → ℕ) (n : ℕ) :=
  together (ground ∘ table x y p) n

omit [Fintype ι] [Fintype τ] in
private theorem mix (h : blend x y p) :
    3 * readings x y p n (.inr none) u =
    2 * readings x y p n (.inl false) u + readings x y p n (.inl true) u := by
  simp only [readings,together,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,table]
  cases u i with
  | none => simp [ground]
  | some j => exact h j

omit [Fintype ι] [Fintype τ] in
private theorem mix_back (h : blend y x q) :
    3 * readings x y q n (.inr none) u =
    2 * readings x y q n (.inl true) u + readings x y q n (.inl false) u := by
  simp only [readings,together,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,table]
  cases u i with
  | none => simp [ground]
  | some j => exact h j

omit [Fintype ι] [Fintype τ] in
private theorem fixed (h : ∀ j, p (some j) = q (some j)) (a : Bool ⊕ Option τ)
    (ha : a ≠ .inr none) : readings x y p n a u = readings x y q n a u := by
  rcases a with b|(_|j)
  · cases b <;> rfl
  · exact (ha rfl).elim
  · simp only [readings,together,Function.comp_apply,table,h j]

omit [Fintype ι] in
private theorem limit_entry (hp : blend x y p) (hq : blend y x q)
    (he : ∀ j, p (some j) = q (some j)) :
    let r := readings x y p n
    let s := readings x y q n
    distance r u v = distance s u v ∧
      ∀ a, weight r (distance r) a u v = 0 ↔ weight s (distance s) a u v = 0 := by
  intro r s
  have x₁ : r (.inl false) u = s (.inl false) u := rfl
  have x₂ : r (.inl false) v = s (.inl false) v := rfl
  have y₁ : r (.inl true) u = s (.inl true) u := rfl
  have y₂ : r (.inl true) v = s (.inl true) v := rfl
  have h₁ : 3 * r (.inr none) u = 2 * r (.inl false) u + r (.inl true) u := mix u hp
  have h₂ : 3 * r (.inr none) v = 2 * r (.inl false) v + r (.inl true) v := mix v hp
  have h₃ : 3 * s (.inr none) u = 2 * s (.inl true) u + s (.inl false) u := mix_back u hq
  have h₄ : 3 * s (.inr none) v = 2 * s (.inl true) v + s (.inl false) v := mix_back v hq
  have hr := (presents_distance r u v).1
  have hs := (presents_distance s u v).1
  have rx := hr (.inl false)
  have ry := hr (.inl true)
  have sx := hs (.inl false)
  have sy := hs (.inl true)
  have hd : distance r u v = distance s u v := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a _
      by_cases ha : a = .inr none
      · subst a; omega
      · rw [show r a u = s a u from fixed u he a ha,
            show r a v = s a v from fixed v he a ha]
        exact Nat.sub_le_iff_le_add.mpr (hs a)
    · apply Finset.sup_le
      intro a _
      by_cases ha : a = .inr none
      · subst a; omega
      · rw [← show r a u = s a u from fixed u he a ha,
            ← show r a v = s a v from fixed v he a ha]
        exact Nat.sub_le_iff_le_add.mpr (hr a)
  refine ⟨hd,?_⟩
  rintro (_|a)
  · simp only [weight,hd]
  · simp only [weight,hd]
    by_cases ha : a = .inr none
    · subst a; omega
    · rw [show r a u = s a u from fixed u he a ha,
          show r a v = s a v from fixed v he a ha]

omit [Fintype ι] in
/-- Moving a row between the two trisection points is invisible in the
normalized limit, on all words and with all labels fixed. -/
theorem limits (hp : blend x y p) (hq : blend y x q)
    (he : ∀ j, p (some j) = q (some j)) (n : ℕ) :
    Same (table x y p) (table x y q) n := by
  refine ⟨funext fun u => funext fun v => (limit_entry u v hp hq he).1,?_⟩
  funext X a
  apply Matrix.ext
  intro u v
  change chart (readings x y p n) (distance (readings x y p n)) 0 X a u v =
    chart (readings x y q n) (distance (readings x y q n)) 0 X a u v
  have hw := (limit_entry u v hp hq he).2 a
  by_cases h : weight (readings x y p n) (distance (readings x y p n)) a u v = 0
  · simp only [chart,h,hw.mp h]
  · simp only [chart,Complex.ofReal_zero,zero_pow h,zero_pow (mt hw.mpr h)]


variable [DecidableEq τ]

abbrev Bits (τ : Type*) := τ → ZMod 2

def rows (a : ZMod 2) (s : Option τ) (i : Bits τ) := 3 - parity a s i

def endpoint (a : ZMod 2) (i : Bits τ) := if ∑ j, i j = a then 3 else 0

omit [DecidableEq τ] in
theorem binary (a : ZMod 2) : Box.Interior 3 (parity (τ := τ) a) := by
  rintro (_|j) i <;> simp only [parity] <;> split <;> omega

omit [DecidableEq τ] in
theorem row_blend (a b : ZMod 2) (hab : a ≠ b) :
    blend (endpoint (τ := τ) a) (endpoint b) (rows a) := by
  intro i
  have he : ∑ j, i j = a ∨ ∑ j, i j = b := by
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have hc := ZMod.val_lt (∑ j, i j)
    have hne : a.val ≠ b.val := fun e => hab (ZMod.val_injective 2 e)
    by_cases h : (∑ j, i j).val = a.val
    · exact Or.inl (ZMod.val_injective 2 h)
    · exact Or.inr (ZMod.val_injective 2 (by omega))
  rcases he with h|h
  · simp [rows,endpoint,parity,h,hab]
  · simp [rows,endpoint,parity,h,Ne.symm hab]

theorem marginals (a b : ZMod 2) : Marginals (rows (τ := τ) a) (rows b) := by
  intro s
  obtain ⟨e,he⟩ := parity_marginals (τ := τ) a b s
  exact ⟨e,fun j hj i => by rw [rows,rows,he j hj]⟩

def system (a : ZMod 2) := table (endpoint (τ := τ) 0) (endpoint 1) (rows a)

omit [DecidableEq τ] in
theorem indistinguishable (n : ℕ) :
    Same (system (τ := τ) 0) (system 1) n :=
  limits (row_blend 0 1 zero_ne_one) (row_blend 1 0 one_ne_zero) (fun _ => rfl) n

theorem full (a : ZMod 2) (b : HilbertMetric.AnalyticResponse.regular (Bits τ)) :
    Column.Bounded (system a) b ↔ b ∈ Column.orders (fun _ => 3) := by
  have heights (i : Bits τ) : Finset.univ.sup (fun s => system a s i) = 3 := by
    refine le_antisymm (Finset.sup_le fun s _ => ?_) ?_
    · rcases s with (_|_)|j
      · simp only [system,table,endpoint]; split <;> omega
      · simp only [system,table,endpoint]; split <;> omega
      · exact Nat.sub_le _ _
    have ha := Finset.le_sup (f := fun s => system a s i) (Finset.mem_univ (.inl false))
    have hb := Finset.le_sup (f := fun s => system a s i) (Finset.mem_univ (.inl true))
    by_cases hi : ∑ j, i j = 0
    · simpa only [system,table,endpoint,hi,if_true] using ha
    · have h : ∑ j, i j = 1 := by
        apply ZMod.val_injective 2
        have := ZMod.val_lt (∑ j, i j)
        rw [ZMod.val_one]
        have := mt (ZMod.val_eq_zero _).mp hi
        omega
      simpa only [system,table,endpoint,h,if_true] using hb
  rw [Column.bounded_iff,funext heights]

def budget : Option (Option τ) → ℕ
  | none => 3
  | some _ => 1

theorem distinguishes (a : ZMod 2) :
    Box.accepts 3 (parity (τ := τ) a) (Box.signal 3 (Bits τ)) budget ↔ a = 0 := by
  rw [Box.criteria (by omega) (binary a),and_iff_right (show 3 ≤ budget (τ := τ) none from le_rfl)]
  exact parity_meets a

omit [DecidableEq τ] in
/-- No permutation works on all the labelled interior spectra. -/
theorem incompatible : ¬ Matches (rows (τ := τ) 0) (rows 1) := by
  rintro ⟨e,he⟩
  obtain ⟨i,hi⟩ := (parity_meets (τ := τ) 0).mpr rfl
  apply one_ne_zero ((parity_meets (τ := τ) 1).mp ?_)
  refine ⟨e i,fun s => ?_⟩
  have hx := he s i
  unfold rows at hx
  have : parity 0 s i ≤ 1 := hi s
  change parity 1 s (e i) ≤ 1
  omega

/-- All proper multisets and all limit charts agree at the least possible
number of excited states. The two budget decisions are opposite. -/
theorem sharp :
    Fintype.card (Bits τ) = 2 ^ (Fintype.card (Option τ) - 1) ∧
    Marginals (rows (τ := τ) 0) (rows 1) ∧
    (∀ n, Same (system (τ := τ) 0) (system 1) n) ∧
    Box.accepts 3 (parity (τ := τ) 0) (Box.signal 3 (Bits τ)) budget ∧
    ¬Box.accepts 3 (parity (τ := τ) 1) (Box.signal 3 (Bits τ)) budget :=
  ⟨parity_size, marginals 0 1,indistinguishable,(distinguishes 0).mpr rfl,
    mt (distinguishes 1).mp one_ne_zero⟩

end Segment

namespace Box

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {L : ℕ} {p q : σ → ι → ℕ}

/-- Leave one constrained space unrestricted while keeping the overall
budget. L always suffices on a single space if the ambient test fits. -/
def omitBudget (L : ℕ) (a : σ) (n : Option σ → ℕ) : Option σ → ℕ
  | none => n none
  | some s => if s = a then L else n (some s)

omit [Fintype σ] in
theorem deletion (hL : 0 < L) (hp : Interior L p) (a : σ) (n : Option σ → ℕ) :
    accepts L p (signal L ι) (omitBudget L a n) ↔
      L ≤ n none ∧ Except p (fun s => n (some s)) a := by
  rw [criteria hL hp]
  refine and_congr Iff.rfl (exists_congr fun i => ?_)
  constructor
  · intro hi s hs
    simpa only [omitBudget,if_neg hs] using hi s
  · intro hi s
    by_cases h : s = a
    · simpa only [omitBudget,if_pos h] using (hp s i).2.le
    · simpa only [omitBudget,if_neg h] using hi s h

omit [DecidableEq σ] in
theorem sharp_size [Nonempty σ] (hL : 0 < L) (hp : Interior L p) (hq : Interior L q)
    (h : Marginals p q) {n : Option σ → ℕ}
    (h₁ : accepts L p (signal L ι) n) (h₂ : ¬ accepts L q (signal L ι) n) :
    2 ^ (Fintype.card σ - 1) ≤ Fintype.card ι := by
  classical
  obtain ⟨hn,hi⟩ := (criteria hL hp n).mp h₁
  exact h.size (n := fun s => n (some s)) hi (fun ht => h₂ ((criteria hL hq n).mpr ⟨hn,ht⟩))

theorem linear_size [Nonempty σ] (hL : 0 < L) (hp : Interior L p) {n : Option σ → ℕ}
    (h₁ : ∀ a, accepts L p (signal L ι) (omitBudget L a n))
    (h₂ : ¬ accepts L p (signal L ι) n) : Fintype.card σ ≤ Fintype.card ι := by
  have hh a := (deletion hL hp a n).mp (h₁ a)
  obtain ⟨a⟩ := ‹Nonempty σ›
  exact linear_bound (fun j => (hh j).2) (fun h => h₂ ((criteria hL hp n).mpr ⟨(hh a).1,h⟩))

def budget (L : ℕ) : Option σ → ℕ
  | none => L
  | some _ => 1

theorem linear_attained [Nonempty σ] :
    let p := one_failure (σ := σ)
    let q := fun _ _ : σ => (1 : ℕ)
    (∀ a n, accepts 3 p (signal 3 σ) (omitBudget 3 a n) ↔
      accepts 3 q (signal 3 σ) (omitBudget 3 a n)) ∧
    ¬ accepts 3 p (signal 3 σ) (budget 3) ∧ accepts 3 q (signal 3 σ) (budget 3) ∧
    (∀ n, Same (energies 3 p) (energies 3 q) n) := by
  intro p q
  have hp : Interior 3 p := by intro a i;unfold p one_failure;split <;> omega
  have hq : Interior 3 q := fun _ _ => ⟨by unfold q;omega,by unfold q;omega⟩
  obtain ⟨a⟩ := ‹Nonempty σ›
  refine ⟨fun j n => ?_,?_,?_,fun n => ?_⟩
  · rw [deletion (by omega) hp,deletion (by omega) hq]
    exact and_congr Iff.rfl (linear_sharp j (fun s => n (some s))).1
  · exact fun h => (linear_sharp a (fun _ => 1)).2
      ((criteria (by omega) hp _).mp h).2
  · exact (criteria (by omega) hq _).mpr ⟨le_rfl,a,fun _ => le_rfl⟩
  · exact ⟨(all_copies hp hq n).1,(all_copies hp hq n).2.2⟩

/-- Two labels on two excited levels. Changing the second label swaps
its levels. Each proper observation is preserved up to a permutation. -/
def exampleCosts (aligned : Bool) : Bool → Bool → ℕ
  | false, i => if i then 4 else 1
  | true, i => if i = aligned then 3 else 1

theorem example_interior (a : Bool) : Interior 5 (exampleCosts a) := by
  intro s i
  cases s <;> cases i <;> cases a <;> simp [exampleCosts]

theorem three_levels :
    Marginals (exampleCosts false) (exampleCosts true) ∧
    (∀ n, Same (energies 5 (exampleCosts false)) (energies 5 (exampleCosts true)) n) ∧
    (∀ a, accepts 5 (exampleCosts a) (signal 5 Bool) (budget 5) ↔ a = true) ∧
    (∀ j n, accepts 5 (exampleCosts false) (signal 5 Bool) (omitBudget 5 j n) ↔
      accepts 5 (exampleCosts true) (signal 5 Bool) (omitBudget 5 j n)) := by
  have hm : Marginals (exampleCosts false) (exampleCosts true) := by
    rintro (_|_)
    · refine ⟨Equiv.swap false true,?_⟩
      rintro (_|_) h i
      · exact (h rfl).elim
      · cases i <;> simp [exampleCosts]
    · refine ⟨Equiv.refl _,?_⟩
      rintro (_|_) h i
      · rfl
      · exact (h rfl).elim
  refine ⟨hm,fun n => ?_,fun a => ?_,fun j n => ?_⟩
  · have h := all_copies (example_interior false) (example_interior true) n
    exact ⟨h.1,h.2.2⟩
  · rw [criteria (by omega) (example_interior a)]
    cases a <;> simp [Bool.forall_bool,Bool.exists_bool,budget,exampleCosts]
  · rw [deletion (by omega) (example_interior false),deletion (by omega) (example_interior true)]
    exact and_congr Iff.rfl (hm.except_iff j (fun s => n (some s)))

end Box

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
