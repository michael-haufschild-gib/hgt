import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactDimensions

/-!
# Exact joint detector dimensions for polynomial contact

At n ≥ 3 labelled branches agreeing modulo X^d, the marked change is
X^(d+m) at a reference branch, where m is below the missing length r.
Every A-stable detector distinguishing it needs at least m+1 states
on compatible inputs and d+(n−1)(m+1) states on unrestricted inputs.
The minima are simultaneously attainable by one detector.

The restricted kernel is bounded by the law reduced to length m+1.
Every ambient ideal preserving the reading must vanish on every branch
to order d+m+1. These are different consequences of the same cutoff.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module Continuation RelativeDuality Profile
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

variable {A : Subalgebra k (Branches k ι)} {P I : Submodule k (Branches k ι)}

omit [Fintype ι] [DecidableEq ι] in
theorem required_order {l j : ℕ} (I : Ideal k[X]) (he : X^l ∈ I)
    (hn : X^j ∉ I) {a : k[X]} (ha : a ∈ I) : X^(j+1) ∣ a := by
  let b := Submodule.IsPrincipal.generator I
  have hh (c : k[X]) : c ∈ I ↔ b ∣ c := by
    rw [← Ideal.mem_span_singleton,show Ideal.span {b} = I from Ideal.span_singleton_generator I]
  obtain ⟨s,_,hs⟩ := (dvd_prime_pow prime_X l).mp ((hh _).mp he)
  have hl : j < s := by
    by_contra! h
    exact hn ((hh _).mpr (hs.dvd_iff_dvd_left.mpr (pow_dvd_pow _ h)))
  exact (pow_dvd_pow X hl).trans (hs.dvd_iff_dvd_left.mp ((hh _).mp ha))

/-- On one site stability under A gives stability under the whole
polynomial ring because the proper images prescribe that coordinate. -/
def onSite {p : k[X]} (hn : 2 < Fintype.card ι) (ha : Proper p A)
    (hs : Stable (action A) P) (b : k[X]) (i : ι) : Ideal k[X] where
  carrier := {c | spike b i c ∈ P}
  zero_mem' := by simp [spike]
  add_mem' := by
    intro x y hx hy
    change spike b i (x+y) ∈ P
    rw [spike,mul_add,Pi.single_add]
    exact P.add_mem hx hy
  smul_mem' := by
    intro a c hc
    obtain ⟨x,hx,he,_⟩ := pair_lift ha hn i i a
    change spike b i (a*c) ∈ P
    rw [mul_comm,← he,← spike_mul,mul_comm]
    exact hs ⟨x,hx⟩ _ hc

omit [Fintype ι] [DecidableEq ι] in
theorem extend_ideal (A : Subalgebra k (Branches k ι)) (hi : RightIdeal I) :
    Stable (action A) (A.toSubmodule ⊔ I) := by
  rintro a _ hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,A.mul_mem a.property hx,_,
    show a.val * y ∈ I from by rw [mul_comm];exact hi y hy _,rfl⟩

variable {d r m : ℕ} {o : ι} {u : ι → AdjoinRoot ((X : k[X])^r)}
  {v : AdjoinRoot ((X : k[X])^r)}

def shortened (h : Parameters (X^d) (X^r) o u v) (m : ℕ) :=
  (realization h).toSubmodule ⊔ multiples ι (X^d*X^(m+1))

theorem spike_shortened (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (i : ι) (a : k[X]) :
    spike (X^d) i a ∈ shortened h m ↔ X^(m+1) ∣ a := by
  rw [shortened,reduced_law (monic_X_pow d).ne_zero hn h (monic_X_pow (m+1))
    (pow_dvd_pow _ hm)]
  exact mem_spike (h.lower (monic_X_pow (m+1)) (pow_dvd_pow _ hm)) (monic_X_pow d).ne_zero i a

omit [Fintype ι] [DecidableEq ι] in
theorem next_power (k : Type*) [Field k] (m : ℕ) : ¬(X : k[X])^(m+1) ∣ X^m := by
  exact not_dvd_of_natDegree_lt (monic_X_pow _).ne_zero (by rw [natDegree_X_pow,natDegree_X_pow];omega)

/-- The exact limit on the part of a detector kernel in the compatible
space. Equality is attained by the shortened law itself. -/
theorem restriction (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (ha : (realization h).toSubmodule ≤ P)
    (hs : Stable (action (realization h)) P) (hb : spike (X^d) o (X^m) ∉ P) :
    P.submoduleOf (compatible ι (X^d)) ≤ (shortened h m).submoduleOf (compatible ι (X^d)) := by
  intro x hx
  change x.val ∈ P at hx
  change x.val ∈ shortened h m
  obtain ⟨a,ha'⟩ := (proper h).correct x.property o (another hn o)
  let J := onSite hn (proper h) hs (X^d) o
  have he : X^r ∈ J :=
    ha ((mem_spike h (monic_X_pow d).ne_zero o (X^r)).mpr dvd_rfl)
  have hz : a ∈ J := by
    change spike (X^d) o a ∈ P
    simpa only [sub_sub_cancel] using P.sub_mem hx (ha ha')
  have hh := (spike_shortened hn h hm o a).mpr (required_order J he hb hz)
  simpa only [sub_add_cancel] using (shortened h m).add_mem
    (show x.val - spike (X^d) o a ∈ shortened h m from Submodule.mem_sup_left ha') hh

/-- A surviving right ideal cannot remove a single coefficient before
the common cutoff on any branch, including the unmarked branches. -/
theorem ambient_ideal (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (hi : RightIdeal I)
    (hb : spike (X^d) o (X^m) ∉ (realization h).toSubmodule ⊔ I) :
    I ≤ multiples ι (X^d*X^(m+1)) := by
  let U := (realization h).toSubmodule ⊔ I
  have hs := extend_ideal (realization h) hi
  have hle := restriction hn h hm le_sup_left hs hb
  intro x hx i
  let J := onSite hn (proper h) hs 1 i
  have eq (a : ℕ) : spike (1 : k[X]) i (X^(d+a)) = spike (X^d) i (X^a) := by
    rw [spike,one_mul,pow_add,spike]
  have h0 : (X : k[X])^(d+r) ∈ J := by
    change spike 1 i (X^(d+r)) ∈ U
    rw [eq]
    exact Submodule.mem_sup_left ((mem_spike h (monic_X_pow d).ne_zero i (X^r)).mpr dvd_rfl)
  have h1 : (X : k[X])^(d+m) ∉ J := by
    change spike 1 i (X^(d+m)) ∉ U
    rw [eq]
    intro he
    let y : compatible ι ((X : k[X])^d) := ⟨_,compatible_spike _ i (X^m)⟩
    have hy : y ∈ U.submoduleOf (compatible ι (X^d)) := he
    exact next_power k m ((spike_shortened hn h hm i (X^m)).mp (hle hy))
  have hh : x i ∈ J := by
    apply Submodule.mem_sup_right
    change spike 1 i (x i) ∈ I
    rw [spike,Pi.single_mul_left (f := x),mul_comm]
    exact hi x hx _
  rw [← pow_add,← add_assoc]
  exact required_order J h0 h1 hh

/-- One detector, with dimension budgets on arbitrary and on compatible inputs. -/
def Both (A : Subalgebra k (Branches k ι)) (p : k[X]) (b : Branches k ι) (l n : ℕ) :=
  ∃ P : Submodule k (Branches k ι), A.toSubmodule ≤ P ∧ Stable (action A) P ∧
    b ∉ P ∧ Small (P.submoduleOf (compatible ι p)) l ∧ Small P n

/-- A test on compatible inputs alone. It need not have finite dimension
on the surrounding space. -/
def Within (A : Subalgebra k (Branches k ι)) (p : k[X]) (b : Branches k ι) (l : ℕ) :=
  ∃ P : Submodule k (Branches k ι), A.toSubmodule ≤ P ∧ Stable (action A) P ∧
    b ∉ P ∧ Small (P.submoduleOf (compatible ι p)) l

theorem within_iff (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (l : ℕ) :
    Within (realization h) (X^d) (spike (X^d) o (X^m)) l ↔ m+1 ≤ l := by
  have H := restricted_dimension (monic_X_pow d).ne_zero hn h (monic_X_pow (m+1))
    (pow_dvd_pow _ hm)
  dsimp only at H
  rw [natDegree_X_pow] at H
  constructor
  · rintro ⟨P,ha,hs,hb,hN⟩
    exact H.2.ge.trans (hN.mono (restriction hn h hm ha hs hb)).2
  · intro hle
    refine ⟨shortened h m,le_sup_left,extend_ideal _ (multiples_ideal _ _),?_,
      H.1,H.2.le.trans hle⟩
    exact mt (spike_shortened hn h hm _ _).mp (next_power k m)

theorem outside_le (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) {n : ℕ} (hs : retains (action (realization h))
      (realization h).toSubmodule (spike (X^d) o (X^m)) n) :
    d + (Fintype.card ι - 1) * (m+1) ≤ n := by
  obtain ⟨J,hJ,hb,hf,hl⟩ := (memory_iff_image _ _ _).mp hs
  have he := ambient_ideal hn h hm hJ hb
  have hd := image_dimension (monic_X_pow d).ne_zero hn h (monic_X_pow (m+1)) (pow_dvd_pow _ hm)
  rw [natDegree_X_pow,natDegree_X_pow] at hd
  have ha : Small (cut (realization h) J) n := ⟨hf,hl⟩
  have hc : cut (realization h) J ≤ cut (realization h) (multiples ι (X^d*X^(m+1))) :=
    fun _ hx => he hx
  exact hd.2.ge.trans (ha.mono hc).2

theorem joint (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (l n : ℕ) :
    Both (realization h) (X^d) (spike (X^d) o (X^m)) l n ↔
      m+1 ≤ l ∧ d + (Fintype.card ι - 1) * (m+1) ≤ n := by
  constructor
  · rintro ⟨P,ha,hs,hb,hc,hN⟩
    exact ⟨(within_iff hn h hm l).mp ⟨P,ha,hs,hb,hc⟩,outside_le hn h hm ⟨P,ha,hs,hb,hN⟩⟩
  · rintro ⟨hl,hN⟩
    have hd := image_dimension (monic_X_pow d).ne_zero hn h (monic_X_pow (m+1)) (pow_dvd_pow _ hm)
    rw [natDegree_X_pow,natDegree_X_pow] at hd
    have Hr : retains (action (realization h)) (shortened h m) (spike (X^d) o (X^m)) n := by
      apply (retains_iff_right_ideal (realization h) (shortened h m)
        (extend_ideal _ (multiples_ideal ι (X^d*X^(m+1)))) _ _).mpr
      refine ⟨multiples ι (X^d*X^(m+1)),multiples_ideal _ _,?_,hd.1,hd.2.le.trans hN⟩
      rw [sup_eq_left.mpr (show multiples ι (X^d*X^(m+1)) ≤ shortened h m from le_sup_right)]
      exact mt (spike_shortened hn h hm _ _).mp (next_power k m)
    obtain ⟨P,ha,hs,hb,hP⟩ := Hr
    have H := restricted_dimension (monic_X_pow d).ne_zero hn h (monic_X_pow (m+1))
      (pow_dvd_pow _ hm)
    dsimp only at H
    rw [natDegree_X_pow] at H
    have hc : Small ((shortened h m).submoduleOf (compatible ι (X^d))) l :=
      ⟨H.1,H.2.le.trans hl⟩
    exact ⟨P,le_sup_left.trans ha,hs,hb,hc.mono (fun _ hx => ha hx),hP⟩

theorem unrestricted_iff (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hm : m < r) (n : ℕ) :
    retains (action (realization h)) (realization h).toSubmodule (spike (X^d) o (X^m)) n ↔
      d + (Fintype.card ι - 1) * (m+1) ≤ n := by
  refine ⟨outside_le hn h hm,fun hle => ?_⟩
  obtain ⟨P,ha,hs,hb,_,hP⟩ := (joint hn h hm (m+1) n).mpr ⟨le_rfl,hle⟩
  exact ⟨P,ha,hs,hb,hP⟩

/-- At the last surviving coefficient every successful scalar readout
has the same multiplication radical on the unrestricted algebra. -/
theorem radical (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hr : 0 < r) (f : Dual k (Branches k ι))
    (hf : (realization h).toSubmodule ≤ LinearMap.ker f)
    (hb : f (spike (X^d) o (X^(r-1))) ≠ 0) :
    LinearMap.ker (pairing f) = multiples ι (X^d*X^r) := by
  have he := ambient_ideal hn h (show r-1 < r by omega) (pairing_right f)
    (fun hx => hb (LinearMap.mem_ker.mp ((sup_le hf (pairing_le f)) hx)))
  rw [Nat.sub_add_cancel hr] at he
  refine le_antisymm he ?_
  intro x hx
  rw [mem_pairing_ker]
  exact fun y => LinearMap.mem_ker.mp (hf (all_multiple h (multiples_ideal _ _ x hx y)))

/-- The exact shortfall of a single detector on unrestricted inputs.
It vanishes at full length, independently of the chosen readout. -/
theorem invisible_dimension (hn : 2 < Fintype.card ι) (h : Parameters (X^d) (X^r) o u v)
    (hr : 0 < r) (f : Dual k (Branches k ι))
    (hf : (realization h).toSubmodule ≤ LinearMap.ker f)
    (hb : f (spike (X^d) o (X^(r-1))) ≠ 0) :
    let H := responses (action (realization h)) f
    let K := LinearMap.ker H
    (realization h).toSubmodule ≤ K ∧
      finrank k (LinearMap.range H) = d + (Fintype.card ι - 1)*r ∧
      size K (realization h).toSubmodule = (Fintype.card ι - 2)*(d-r) := by
  intro H K
  have ha : (realization h).toSubmodule ≤ K :=
    stable_ker_maximal (fun a _ hx => (realization h).mul_mem a.property hx) hf
  have hd := codim_law (monic_X_pow d).ne_zero hn h
  haveI := hd.1
  haveI := Module.Finite.of_surjective (Submodule.factor ha) (Submodule.factor_surjective ha)
  haveI := H.quotKerEquivRange.finiteDimensional
  have he : finrank k (LinearMap.range H) = d + (Fintype.card ι - 1)*r := by
    have e := rank_eq_image (realization h) f
    rw [radical hn h hr f hf hb,(image_dimension (monic_X_pow d).ne_zero hn h (monic_X_pow r)
      dvd_rfl).2,natDegree_X_pow,natDegree_X_pow] at e
    exact e
  refine ⟨ha,he,?_⟩
  have hsum := size_formula K (realization h).toSubmodule
  rw [sup_eq_left.mpr ha,hd.2,H.quotKerEquivRange.finrank_eq,he,natDegree_X_pow,natDegree_X_pow]
    at hsum
  have hrd : r ≤ d := by
    have ee := natDegree_le_of_dvd h.2.1 (monic_X_pow d).ne_zero
    rwa [natDegree_X_pow,natDegree_X_pow] at ee
  rw [show Fintype.card ι - 1 = Fintype.card ι - 2 + 1 by omega,
    Nat.add_mul,Nat.add_mul,one_mul,one_mul] at hsum
  rw [Nat.mul_sub]
  omega

end
end HTGeometry.ConstraintRelativity.Contact
