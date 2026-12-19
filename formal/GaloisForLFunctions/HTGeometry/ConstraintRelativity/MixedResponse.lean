import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# How much space detects a mixed response?

Replace d scalar controls with commuting endomorphisms. Compare the product
of the controls on a marked vector with arbitrary sums of square responses.
The quotient by those sums carries d commuting square-zero operators. Each
operator doubles the dimension needed to retain the full product.
-/

namespace HTGeometry.ConstraintRelativity.MixedResponse
open Module Continuation
noncomputable section

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {d : ℕ}

/-- The product in order of application. -/
def mixed : {d : ℕ} → (Fin d → Module.End k V) → V → V
  | 0, _, v => v
  | n+1, T, v => mixed (d := n) (fun i => T i.succ) (T 0 v)

theorem mixed_natural (T : Fin d → Module.End k V) (S : Fin d → Module.End k W)
    (p : V →ₗ[k] W) (h : ∀ i x, p (T i x) = S i (p x)) (v : V) :
    p (mixed T v) = mixed S (p v) := by
  induction d generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [mixed, mixed, ih (fun i : Fin n => T i.succ) (fun i => S i.succ)
      (fun i => h i.succ), h]

/-- A nonzero full product of commuting square-zero maps requires 2^d dimensions. -/
theorem dimension [FiniteDimensional k V] (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (hs : ∀ i x, T i (T i x) = 0)
    (v : V) (hv : mixed T v ≠ 0) : 2^d ≤ finrank k V := by
  induction d generalizing V with
  | zero =>
    haveI : Nontrivial V := nontrivial_of_ne v 0 hv
    exact finrank_pos
  | succ n ih =>
    let R := LinearMap.range (T 0)
    have stable : ∀ i : Fin n, ∀ z ∈ R, T i.succ z ∈ R := by
      intro i z hz
      obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hz
      exact ⟨T i.succ y,(hc _ _ _).symm⟩
    let S : Fin n → Module.End k R := fun i => (T i.succ).restrict (stable i)
    have sc : ∀ i j z, S i (S j z) = S j (S i z) := fun i j z =>
      Subtype.ext (hc i.succ j.succ z)
    have ss : ∀ i z, S i (S i z) = 0 := fun i z => Subtype.ext (hs i.succ z)
    let w : R := ⟨T 0 v,v,rfl⟩
    have hw : mixed S w ≠ 0 := by
      intro e
      apply hv
      change mixed (d := n) (fun i => T i.succ) (R.subtype w) = 0
      rw [← mixed_natural S _ R.subtype (fun _ _ => rfl),e,map_zero]
    have hr : 2^n ≤ finrank k R := ih S sc ss w hw
    have hle : R ≤ LinearMap.ker (T 0) := by
      intro z hz
      obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hz
      exact LinearMap.mem_ker.mpr (hs 0 y)
    rw [Nat.pow_succ, Nat.mul_two, ← (T 0).finrank_range_add_finrank_ker]
    exact Nat.add_le_add hr (hr.trans (Submodule.finrank_mono hle))

/-- Joint response of the d squares to independent inputs. -/
def squares (T : Fin d → Module.End k V) : (Fin d → V) →ₗ[k] V where
  toFun a := ∑ i, T i (T i (a i))
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

theorem square_mem (T : Fin d → Module.End k V) (i : Fin d) (x : V) :
    T i (T i x) ∈ LinearMap.range (squares T) := by
  refine ⟨fun j => if j = i then x else 0,?_⟩
  change ∑ j, T j (T j (if j = i then x else 0)) = _
  rw [Fintype.sum_eq_single i (fun j hj => by simp [hj]),if_pos rfl]

theorem square_stable (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (j : Fin d) :
    LinearMap.range (squares T) ≤ (LinearMap.range (squares T)).comap (T j) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨fun i => T j (a i),?_⟩
  change ∑ i, T i (T i (T j (a i))) = T j (∑ i, T i (T i (a i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc j i, hc j i]

/-- Every finite invariant quotient which kills the square responses but
retains the product has dimension at least 2^d. -/
theorem dimension_of_survival (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (v : V)
    (N : Submodule k V) [FiniteDimensional k (V ⧸ N)] (hn : Stable T N)
    (hN : LinearMap.range (squares T) ≤ N) (hv : mixed T v ∉ N) :
    2^d ≤ finrank k (V ⧸ N) := by
  let S : Fin d → Module.End k (V ⧸ N) := fun i => N.mapQ N (T i) (hn i)
  have he : ∀ i x, N.mkQ (T i x) = S i (N.mkQ x) := fun _ _ => rfl
  have hc' : ∀ i j x, S i (S j x) = S j (S i x) := by
    intro i j x
    obtain ⟨x,rfl⟩ := N.mkQ_surjective x
    rw [← he,← he,← he,← he,hc i j]
  have hs' : ∀ i x, S i (S i x) = 0 := by
    intro i x
    obtain ⟨x,rfl⟩ := N.mkQ_surjective x
    rw [← he,← he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hN (square_mem T i x)
  apply dimension S hc' hs' (N.mkQ v)
  rw [← mixed_natural T S N.mkQ he, Ne, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hv

/-- Without any nilpotence hypothesis, all square responses may be
removed together before applying the dimension bound. -/
theorem quotient_dimension [FiniteDimensional k V] (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (v : V)
    (hv : mixed T v ∉ LinearMap.range (squares T)) :
    2^d ≤ finrank k (V ⧸ LinearMap.range (squares T)) :=
  dimension_of_survival T hc v _ (square_stable T hc) le_rfl hv

/-- A scalar detector can also be tested by continuing all the controls.
Even when the starting space is infinite, finite rank forces this bound. -/
theorem continuation_bound (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (v : V) (f : V →ₗ[k] k)
    (hf : LinearMap.range (squares T) ≤ LinearMap.ker f) (hv : f (mixed T v) ≠ 0)
    [FiniteDimensional k (LinearMap.range (responses T f))] :
    2^d ≤ finrank k (LinearMap.range (responses T f)) := by
  have h := stable_ker_maximal (T := T) (square_stable T hc) hf
  let e := (responses T f).quotKerEquivRange
  haveI := e.symm.finiteDimensional
  rw [← e.finrank_eq]
  apply dimension_of_survival T hc v _ (stable_ker T f) h
  intro he
  exact hv (congrFun (LinearMap.mem_ker.mp he) [])

/-- Every smaller commuting experiment admits a response to the product. -/
theorem realizable_below [FiniteDimensional k V] (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (v : V) (h : finrank k V < 2^d) :
    ∃ a, squares T a = mixed T v := by
  by_contra hh
  exact h.not_ge ((quotient_dimension T hc v hh).trans (Submodule.finrank_quotient_le _))

/-- Coefficients of all squarefree monomials in d controls. -/
abbrev State (k : Type*) (d : ℕ) := (Fin d → Bool) → k

theorem state_dimension (k : Type*) [Field k] (d : ℕ) :
    finrank k (State k d) = 2^d := by
  simp [State]

/-- Multiplication by a coordinate subject to Xᵢ² = q. Setting q = 0 gives
the commuting creation operators. Setting q = t² splits the sites at ±t. -/
def shift (q : k) (i : Fin d) : Module.End k (State k d) where
  toFun a b := if b i then a (Function.update b i false)
                else q * a (Function.update b i true)
  map_add' a c := by
    funext b
    cases h : b i <;> simp [h,mul_add]
  map_smul' c a := by
    funext b
    cases h : b i <;> simp [h,mul_left_comm]

theorem shift_comm (q : k) (i j : Fin d) (a : State k d) :
    shift q i (shift q j a) = shift q j (shift q i a) := by
  by_cases h : i = j
  · rw [h]
  funext b
  cases hi : b i <;> cases hj : b j <;>
    simp [shift,hi,hj,Function.update_of_ne h,Function.update_of_ne (Ne.symm h),
      Function.update_comm h]

theorem shift_square (q : k) (i : Fin d) (a : State k d) :
    shift q i (shift q i a) = q • a := by
  funext b
  cases h : b i
  · have e : Function.update b i false = b := by
      rw [← h, Function.update_eq_self]
    simp [shift,h,Function.update_idem,e]
  · have e : Function.update b i true = b := by
      rw [← h, Function.update_eq_self]
    simp [shift,h,Function.update_idem,e]

/-- A basis vector, indexed by its occupancy pattern. -/
def atom (b : Fin d → Bool) : State k d := fun c => if c = b then 1 else 0

private def slice (b : Bool) : State k (d+1) →ₗ[k] State k d where
  toFun x y := x (Fin.cons b y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slice_succ (q : k) (b : Bool) (i : Fin d) (a : State k (d+1)) :
    slice b (shift q i.succ a) = shift q i (slice b a) := by
  funext y
  simp [slice,shift]

private theorem atom_slice (c : Bool) (y : Fin d → Bool) :
    Fin.cons c y = (fun _ => false) ↔ c = false ∧ y = (fun _ => false) := by
  have e : (fun _ : Fin (d+1) => false) =
      Fin.cons false (fun _ : Fin d => false) := (Fin.cons_self_tail _).symm
  rw [e, Fin.cons_inj]

private theorem first_atom (q : k) (b : Bool) :
    slice (k := k) (d := d) b (shift q 0 (atom (fun _ => false))) =
      if b then atom (fun _ => false) else 0 := by
  funext y
  have e (c : Bool) : Function.update (Fin.cons (α := fun _ : Fin (d+1) => Bool) b y) 0 c = Fin.cons c y := by
    funext i
    cases i using Fin.cases <;> simp
  cases b <;> simp [slice,shift,atom,e,atom_slice]

theorem mixed_zero (T : Fin d → Module.End k V) : mixed T 0 = 0 := by
  induction d with
  | zero => rfl
  | succ n ih => rw [mixed,map_zero,ih]

/-- The full product takes the constant monomial to the top monomial,
independently of the splitting parameter. -/
theorem mixed_atom (q : k) (d : ℕ) :
    mixed (shift q) (atom (d := d) (fun _ => false)) = atom (fun _ => true) := by
  induction d with
  | zero =>
    have h : (fun _ : Fin 0 => false) = (fun _ => true) := by
      funext i
      exact Fin.elim0 i
    rw [h]
    rfl
  | succ d ih =>
    funext x
    obtain ⟨b,y,rfl⟩ : ∃ b y, x = Fin.cons b y :=
      ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩
    change slice b (mixed (shift q) (atom (fun _ => false))) y = _
    rw [mixed, mixed_natural _ (shift q) (slice b) (slice_succ q b), first_atom]
    have e : (fun _ : Fin (d+1) => true) =
      Fin.cons true (fun _ : Fin d => true) := (Fin.cons_self_tail _).symm
    cases b <;> simp [mixed_zero,ih,atom,e,Fin.cons_inj]

/-- At the threshold the product is detectable. -/
theorem sharp (k : Type*) [Field k] (d : ℕ) :
    ∃ (T : Fin d → Module.End k (State k d)) (v : State k d),
      (∀ i j x, T i (T j x) = T j (T i x)) ∧ mixed T v ∉ LinearMap.range (squares T) := by
  refine ⟨shift 0,atom (fun _ => false),shift_comm 0,?_⟩
  rintro ⟨a,h⟩
  rw [mixed_atom] at h
  have he := congrFun h (fun _ => true)
  simp [squares,shift_square,atom] at he

private theorem saturated [FiniteDimensional k V] (T : Fin d → Module.End k V)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (hs : ∀ i x, T i (T i x) = 0)
    (v : V) (f : V →ₗ[k] k) (hv : f (mixed T v) ≠ 0) (hd : finrank k V = 2^d) :
    finrank k (LinearMap.range (responses T f)) = 2^d := by
  apply Nat.le_antisymm
  · rw [← (responses T f).quotKerEquivRange.finrank_eq,← hd]
    exact Submodule.finrank_quotient_le _
  · refine continuation_bound T hc v f ?_ hv
    rintro _ ⟨a,rfl⟩
    simp [squares,hs]

/-- Reading the top monomial forces full rank, even if no other value of
the scalar readout is specified. -/
theorem full_rank (f : State k d →ₗ[k] k) (hf : f (atom (fun _ => true)) ≠ 0) :
    finrank k (LinearMap.range (responses (shift 0) f)) = 2^d := by
  refine saturated (V := State k d) (d := d) (shift (0:k)) (shift_comm 0)
    (fun i x => by rw [shift_square,zero_smul]) (atom (fun _ => false)) f ?_
    (state_dimension k d)
  rw [mixed_atom]
  exact hf

end
end HTGeometry.ConstraintRelativity.MixedResponse
