import GaloisForLFunctions.HTGeometry.Thermofield.MirrorPrecision
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PolynomialProfile

/-!
# Simultaneous state budgets for analytic columns of Gibbs mirrors

In a column over the ground level, boundedness under energy e requires
vanishing of entry i to order eᵢ. Require a single detector to use at
most nₛ dimensions on columns already bounded for each specified spectrum
s, and to annihilate columns bounded for the full family. The exact
criterion is failure of all the shifted orders at one common entry.
-/

open Filter Topology Module
open scoped RealInnerProductSpace
open HilbertMetric.AnalyticResponse
open HTGeometry.ConstraintRelativity
open HTGeometry.ConstraintRelativity.Continuation

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Column
noncomputable section

variable {ι σ : Type*}

/-- Selection of one analytic entry as a one-label response. -/
def coord (i : ι) : regular ι →ₗ[ℝ] regular Unit where
  toFun b := ⟨fun _ => b.val i,fun _ => b.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates have their prescribed orders of vanishing. -/
def orders (e : ι → ℕ) : Submodule ℝ (regular ι) where
  carrier := {b | ∀ i, coord i b ∈ realized (row (e i))}
  zero_mem' i := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun {_ _} h g i => by rw [map_add]; exact Submodule.add_mem _ (h i) (g i)
  smul_mem' := fun c _ h i => by rw [map_smul]; exact Submodule.smul_mem _ c (h i)

theorem mem_orders (e : ι → ℕ) (b : regular ι) :
    b ∈ orders e ↔ ∀ i, coord i b ∈ realized (row (e i)) := Iff.rfl

theorem at_order (m : ℕ) (i : ι) (b : regular ι) :
    coord i b ∈ realized (row m) ↔ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), t^m * g t = b.val i t := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨g,hg,?_⟩
    filter_upwards [he] with t ht
    have h : ⟪row m () t, g t⟫ = b.val i t := ht () (Finset.mem_univ _)
    rwa [Real.inner_apply,row] at h
  · rintro ⟨g,hg,he⟩
    refine ⟨g,hg,?_⟩
    filter_upwards [he] with t ht
    intro j _
    change ⟪row m j t, g t⟫ = b.val i t
    rwa [Real.inner_apply,row]

theorem lower_order {l m : ℕ} (h : l ≤ m) :
    realized (row m) ≤ realized (row l) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  intro b hb
  have he : coord () b = b := by apply Subtype.ext; funext j; cases j; rfl
  rw [← he,at_order] at hb ⊢
  obtain ⟨g,hg,hg'⟩ := hb
  refine ⟨_,(analyticAt_id.pow u).mul hg,?_⟩
  filter_upwards [hg'] with t ht
  change t^l * (t^u * g t) = _
  rw [← mul_assoc,← pow_add,ht]

theorem zero_order (i : ι) (b : regular ι) : coord i b ∈ realized (row 0) :=
  (at_order _ _ _).mpr ⟨_,b.property i,Eventually.of_forall fun t => by rw [pow_zero,one_mul]⟩

theorem no_promise : orders (fun _ : ι => 0) = ⊤ :=
  eq_top_iff.mpr fun b _ i => zero_order i b

theorem times_order {b : regular ι} {m : ℕ} {i : ι}
    (h : coord i b ∈ realized (row m)) (u : ℕ) :
    coord i ((shift ι ^ u) b) ∈ realized (row (u + m)) := by
  rw [at_order] at h ⊢
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with t ht
  rw [pow_add,mul_assoc,ht,shift_pow]

theorem stable (e : ι → ℕ) : Stable (single (shift ι)) (orders e) := by
  intro _ b hb i
  have h := times_order (hb i) 1
  rw [pow_one] at h
  exact lower_order (Nat.le_add_left (e i) 1) h

section Finite
variable [Fintype ι]

/-- A high enough parameter power makes the whole column bounded. -/
theorem uniform (e : ι → ℕ) (b : regular ι) :
    (shift ι ^ Finset.univ.sup e) b ∈ orders e := by
  intro i
  have h := times_order (zero_order i b) (Finset.univ.sup e)
  rw [add_zero] at h
  exact lower_order (Finset.le_sup (f := e) (Finset.mem_univ i)) h

end Finite

/-- A parameter nilpotent modulo the attainable responses is local on
each promise modulo those responses. -/
private theorem local_mod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : End K V} {A D : Submodule K V} {m : ℕ}
    (ha : Stable (single T) A) (hd : Stable (single T) D)
    (hm : ∀ v, (T ^ m) v ∈ A) :
    LocalAtZero (T.restrict (hd ())) (A.submoduleOf D) := by
  intro p hp x
  let U := T.restrict (hd ())
  have hn : (U ^ m) x ∈ A.submoduleOf D := by
    unfold U
    rw [End.pow_restrict]
    exact hm x.val
  have hs : Stable (single U) (A.submoduleOf D) := fun _ _ hx => ha () _ hx
  have hg : IsCoprime (Polynomial.X : Polynomial K) p :=
    Polynomial.irreducible_X.coprime_iff_not_dvd.mpr
      (by rwa [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨a,b,he⟩ := hg.pow_left (m := m)
  have eq := congrArg (Polynomial.aeval U) he
  rw [map_add,mul_comm b p,map_mul,map_pow,Polynomial.aeval_X,map_mul,map_one] at eq
  have h := LinearMap.congr_fun eq x
  rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, End.one_apply] at h
  refine ⟨Polynomial.aeval U b x,?_⟩
  rw [← eq_sub_iff_add_eq.mpr h]
  exact Profile.stable_polynomial.mp hs a _ hn

section Entry
variable [DecidableEq ι]

/-- An analytic function supported at one entry. -/
def entry (i : ι) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) : regular ι :=
  times _ hg (unitReading i)

theorem entry_apply (i : ι) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) (j : ι) (t : ℝ) :
    (entry i g hg).val j t = if j = i then g t else 0 := by
  simp [entry,times,unitReading]

private theorem isolated (i : ι) (b : regular ι) (d : ι → ℕ)
    (hb : coord i b ∈ realized (row (d i))) :
    entry i _ (b.property i) ∈ orders d := by
  intro j
  by_cases h : j = i
  · subst j
    have he : coord i (entry i _ (b.property i)) = coord i b := by
      apply Subtype.ext
      funext _ t
      exact (entry_apply i _ (b.property i) i t).trans (if_pos rfl)
    rwa [he]
  · apply (at_order _ _ _).mpr
    exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun t => by
      rw [entry_apply,if_neg h,mul_zero]⟩

private theorem repair (i : ι) (b : regular ι) (d e : ι → ℕ) (u : ℕ)
    (hb : coord i b ∈ realized (row (u + e i))) :
    entry i _ (b.property i) ∈ orders d ⊔ (orders e).map (shift ι ^ u) := by
  obtain ⟨g,hg,he⟩ := (at_order _ _ _).mp hb
  let y := entry i _ ((analyticAt_id.pow (e i)).mul hg)
  have hy : y ∈ orders e := by
    intro j
    apply (at_order _ _ _).mpr
    by_cases h : j = i
    · subst j
      refine ⟨g,hg,Eventually.of_forall fun t => ?_⟩
      simp only [y,entry_apply,if_true]; rfl
    · exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun t => by
        rw [show y = entry i _ _ from rfl,entry_apply,if_neg h,mul_zero]⟩
  refine Submodule.mem_sup.mpr
    ⟨entry i _ (b.property i) - (shift ι ^ u) y,?_,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩
  intro j
  apply (at_order _ _ _).mpr
  refine ⟨fun _ => 0,analyticAt_const,?_⟩
  filter_upwards [he] with t ht
  change t^(d j)*0 = (entry i _ (b.property i)).val j t - ((shift ι ^ u) y).val j t
  rw [entry_apply,shift_pow,mul_zero]
  unfold y
  rw [entry_apply]
  by_cases h : j = i
  · rw [if_pos h,if_pos h,← ht,pow_add,mul_assoc]
    exact (sub_self _).symm
  · rw [if_neg h,if_neg h,mul_zero,sub_zero]

end Entry

variable [Fintype ι]

/-- A common detector with all the stated budgets exists precisely when
one coordinate fails the full order and all the shifted partial orders. -/
theorem detect (d : ι → ℕ) (e : σ → ι → ℕ) (b : regular ι) (n : σ → ℕ) :
    Profile.feasible (single (shift ι)) (orders d) (fun s => orders (e s)) b n ↔
      ∃ i, coord i b ∉ realized (row (d i)) ∧
        ∀ s, coord i b ∉ realized (row (n s + e s i)) := by
  classical
  rw [Profile.powers (stable d) (fun s => stable (e s)) (fun s => local_mod (stable d) (stable (e s)) (uniform d))]
  constructor
  · intro h
    by_contra! he
    apply h
    have heq : ∑ i, entry i _ (b.property i) = b := by
      apply Subtype.ext
      funext j t
      rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply]
      simp only [entry_apply,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← heq]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : coord i b ∈ realized (row (d i))
    · exact Submodule.mem_sup_left (isolated i b d hi)
    obtain ⟨s,hs⟩ := he i hi
    exact (sup_le_sup_left (le_iSup (fun j => (orders (e j)).map (shift ι ^ n j)) s)
      (orders d)) (repair i b d (e s) (n s) hs)
  · rintro ⟨i,hd,he⟩
    let P := fun m => coord i b ∉ realized (row m)
    have hn : ∃ m, P m := ⟨_,hd⟩
    let l := Nat.find hn
    let Q := (realized (row l)).comap (coord i)
    have h : orders d ⊔ (⨆ s, (orders (e s)).map (shift ι ^ n s)) ≤ Q := by
      apply sup_le
      · exact fun x hx => lower_order (Nat.find_min' hn hd) (hx i)
      · refine iSup_le fun s => ?_
        rintro _ ⟨x,hx,rfl⟩
        exact lower_order (Nat.find_min' hn (he s)) (times_order (hx i) (n s))
    exact fun hm => Nat.find_spec hn (h hm)

/-- A column of independently chosen monomials. -/
def marked (m : ι → ℕ) : regular ι :=
  ⟨fun i t => t ^ m i,fun i => analyticAt_id.pow (m i)⟩

theorem monomials (d : ι → ℕ) (e : σ → ι → ℕ) (m : ι → ℕ) (n : σ → ℕ) :
    Profile.feasible (single (shift ι)) (orders d) (fun s => orders (e s)) (marked m) n ↔
      ∃ i, m i < d i ∧ ∀ s, m i < n s + e s i := by
  have he (i : ι) : coord i (marked m) = datum (m i) := by
    apply Subtype.ext
    funext j t
    exact (datum_apply _ _ _).symm
  rw [detect]
  simp only [he,lift_entry,not_le]

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Column
