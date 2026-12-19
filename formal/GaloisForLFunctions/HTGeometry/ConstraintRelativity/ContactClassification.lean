import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactLaws

/-!
# Every law with common polynomial contact

All proper images determine the compatible space. Each branch alone can
correct any discrepancy. At a fixed branch the ambiguity in a correction
is a principal ideal. Two other branches force its generator g to divide p.
Correction of the coordinate X gives the velocity. Correcting the change
p at each site gives the relative unit weights. This recovers all laws,
without a smoothness, separability or characteristic restriction.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}
  {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

omit [DecidableEq ι] in
theorem pair_lift (h : Proper p A) (hn : 2 < Fintype.card ι) (i j : ι) (a : k[X]) :
    ∃ x ∈ A, x i = a ∧ x j = a := by
  obtain ⟨l,hli,hlj⟩ := third hn i j
  obtain ⟨x,hx,he⟩ := h.2 _ (compatible_diag _ a) l
  exact ⟨x,hx,he _ hli.symm,he _ hlj.symm⟩

/-- Coefficients of changes supported at the chosen site. -/
def branchIdeal (h : Proper p A) (hn : 2 < Fintype.card ι) (o : ι) : Ideal k[X] where
  carrier := {c | spike p o c ∈ A}
  zero_mem' := by simp [spike]
  add_mem' := by
    intro a b ha hb
    change spike p o (a+b) ∈ A
    rw [spike,mul_add,Pi.single_add]
    exact A.add_mem ha hb
  smul_mem' := by
    intro a c hc
    obtain ⟨x,hx,he,_⟩ := pair_lift h hn o o a
    change spike p o (a*c) ∈ A
    rw [mul_comm,← he,← spike_mul]
    exact A.mul_mem hc hx

theorem square (h : Proper p A) (hn : 2 < Fintype.card ι) (o : ι) :
    p ∈ branchIdeal h hn o := by
  obtain ⟨j,hjo⟩ := another hn o
  obtain ⟨l,hlo,hlj⟩ := third hn o j
  obtain ⟨u,hu,eu⟩ := h.2 _ (compatible_spike p o 1) j
  obtain ⟨v,hv,ev⟩ := h.2 _ (compatible_spike p o 1) l
  have he : u*v = spike p o p := by
    funext i
    rw [Pi.mul_apply]
    by_cases hi : i = o
    · subst i; rw [eu o hjo.symm,ev o hlo.symm];simp [spike]
    by_cases hij : i = j
    · subst i; rw [ev j hlj.symm]; simp [spike,Pi.single_eq_of_ne hjo]
    · rw [eu i hij];simp [spike,Pi.single_eq_of_ne hi]
  change spike p o p ∈ A
  rw [← he]
  exact A.mul_mem hu hv

theorem generator (hp : p ≠ 0) (h : Proper p A) (hn : 2 < Fintype.card ι) (o : ι) :
    ∃ g : k[X], g.Monic ∧ g ∣ p ∧ ∀ c, spike p o c ∈ A ↔ g ∣ c := by
  classical
  let I := branchIdeal h hn o
  let b := Submodule.IsPrincipal.generator I
  have he (c : k[X]) : c ∈ I ↔ b ∣ c := by
    rw [← Ideal.mem_span_singleton,show Ideal.span {b} = I from Ideal.span_singleton_generator I]
  have hd := (he _).mp (square h hn o)
  have hb : b ≠ 0 := by
    intro heq
    rw [heq] at hd
    exact hp (zero_dvd_iff.mp hd)
  have eq := normalize_associated b
  refine ⟨normalize b,monic_normalize hb,eq.dvd_iff_dvd_left.mpr hd,fun c => ?_⟩
  exact (he c).trans eq.dvd_iff_dvd_left.symm

omit [Fintype ι] in
private theorem shifted (p : k[X]) (o : ι) (f c : k[X]) :
    spike p o c * diag ι f = spike p o (c*f) := spike_mul _ _ _ _

omit [Fintype ι] in
private theorem add_lifts {a b r s : k[X]} (ha : diag ι a - spike p o r ∈ A)
    (hb : diag ι b - spike p o s ∈ A) :
    diag ι (a+b) - spike p o (r+s) ∈ A := by
  rw [spike,mul_add,Pi.single_add,show diag ι (a+b) = diag ι a + diag ι b from rfl,
    ← sub_add_sub_comm]
  exact A.add_mem ha hb

private theorem multiply_lifts (h : Proper p A) (hn : 2 < Fintype.card ι)
    {a b r s : k[X]} (ha : diag ι a - spike p o r ∈ A)
    (hb : diag ι b - spike p o s ∈ A) :
    diag ι (a*b) - spike p o (r*b+s*a) ∈ A := by
  have hh : spike p o (p*(r*s)) ∈ A :=
    (branchIdeal h hn o).mul_mem_right _ (square h hn o)
  have he : spike p o r * spike p o s = spike p o (p*(r*s)) := by
    rw [spike_mul]
    simp only [spike,Pi.single_eq_same]
    rw [mul_left_comm r]
  have ht := A.sub_mem (A.mul_mem ha hb) hh
  rw [mul_sub,sub_mul,sub_mul,he,shifted,mul_comm (diag ι a) (spike p o s),shifted] at ht
  rw [spike,mul_add,Pi.single_add,← sub_sub,show diag ι (a*b) = diag ι a * diag ι b from rfl]
  rw [sub_sub_eq_add_sub] at ht
  simpa only [add_sub_right_comm,sub_add_cancel,spike] using ht

/-- The correction of every polynomial is forced by the correction of X. -/
theorem lift_polynomial (h : Proper p A) (hn : 2 < Fintype.card ι)
    {c : k[X]} (hc : diag ι X - spike p o c ∈ A) (a : k[X]) :
    diag ι a - spike p o (c * derivative a) ∈ A := by
  induction a using Polynomial.induction_on with
  | C a =>
    rw [derivative_C,mul_zero,spike,mul_zero,Pi.single_zero,sub_zero]
    exact A.algebraMap_mem a
  | add a b ha hb =>
    rw [map_add,mul_add]
    exact add_lifts ha hb
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,mul_add,← mul_assoc]
    exact multiply_lifts h hn ih hc

theorem times_weight (h : Proper p A) (hn : 2 < Fintype.card ι)
    {c : k[X]} {i : ι} (hc : spike p i 1 - spike p o c ∈ A) (b : k[X]) :
    spike p i b - spike p o (c*b) ∈ A := by
  obtain ⟨x,hx,hi,ho⟩ := pair_lift h hn i o b
  have := A.mul_mem hc hx
  rwa [sub_mul,spike_mul,spike_mul,hi,ho,one_mul] at this

theorem lift_tuple (h : Proper p A) (hn : 2 < Fintype.card ι)
    {c : k[X]} {w : Branches k ι} (hc : diag ι X - spike p o c ∈ A)
    (hw : ∀ i, spike p i 1 - spike p o (w i) ∈ A) (a : k[X]) (z : Branches k ι) :
    tuple p a z - spike p o (c * derivative a + ∑ i, w i * z i) ∈ A := by
  have ht := A.sum_mem (t := Finset.univ)
    (fun i _ => times_weight h hn (hw i) (z i))
  rw [Finset.sum_sub_distrib] at ht
  have hs : ∑ i, spike p o (w i * z i) = spike p o (∑ i, w i * z i) := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : j = o
    · subst j;simp [spike,Finset.mul_sum]
    · simp [spike,Pi.single_eq_of_ne hj]
  rw [hs] at ht
  have hd : tuple p a z = diag ι a + ∑ i, spike p i (z i) := by
    change tuple p a z = diag ι a + ∑ i, Pi.single i (p * z i)
    rw [Finset.univ_sum_single (fun i => p * z i)]
    rfl
  rw [hd,spike,mul_add,Pi.single_add,← sub_add_sub_comm]
  exact A.add_mem (lift_polynomial h hn hc a) ht

/-- Every joint law with the prescribed restrictions has the stated
form, with no common polynomial coordinate assumed to lie in it. -/
theorem represents (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (h : Proper p A) (o : ι) :
    ∃ (g : k[X]) (u : ι → AdjoinRoot g) (v : AdjoinRoot g)
      (params : Parameters p g o u v), A = realization params := by
  obtain ⟨g,hg,hd,he⟩ := generator hp h hn o
  obtain ⟨c,hc⟩ := h.correct (compatible_diag p X) o (another hn o)
  choose w hw using fun i => h.correct (compatible_spike p i 1) o (another hn o)
  let u (i : ι) := AdjoinRoot.mk g (w i)
  let v := AdjoinRoot.mk g c
  have mem (a : k[X]) (z : Branches k ι) : tuple p a z ∈ A ↔ defect u v a z = 0 := by
    have hf := lift_tuple h hn hc hw a z
    have ht : defect u v a z = AdjoinRoot.mk g (c * derivative a + ∑ i, w i * z i) := by
      simp only [defect,u,v,map_add,map_mul,map_sum]
    rw [ht,AdjoinRoot.mk_eq_zero,← he]
    constructor
    · intro ha
      simpa only [sub_sub_cancel] using A.sub_mem ha hf
    · intro hs
      simpa only [sub_add_cancel] using A.add_mem hf hs
  have ho : u o = 1 := by
    have ht := hw o
    rw [show spike p o 1 - spike p o (w o) = spike p o (1 - w o) by
      rw [spike,spike,spike,mul_sub,Pi.single_sub],he,← AdjoinRoot.mk_eq_zero,
      map_sub,map_one,sub_eq_zero] at ht
    exact ht.symm
  have hu (i : ι) : IsUnit (u i) := by
    obtain ⟨b,hb⟩ := h.correct (compatible_spike p o 1) i (another hn i)
    rw [spike_eq,subtract,mem] at hb
    have hd' := defect_sub u v 0 0 (Pi.single o 1) (Pi.single i b)
    rw [sub_zero,defect_spike,defect_spike,ho,map_one,mul_one] at hd'
    rw [hd',sub_eq_zero] at hb
    exact IsUnit.of_mul_eq_one _ hb.symm
  have hr : (∑ i, u i) = v * AdjoinRoot.mk g (derivative p) := by
    have h0 : tuple p p (fun _ : ι => -1) ∈ A := by
      rw [show tuple p p (fun _ : ι => -1) = 0 from by funext i; simp [tuple]]
      exact A.zero_mem
    rw [mem,defect] at h0
    simp only [map_neg,map_one,mul_neg,mul_one,Finset.sum_neg_distrib,← sub_eq_add_neg,
      sub_eq_zero] at h0
    exact h0.symm
  refine ⟨g,u,v,⟨hg,hd,ho,hu,hr⟩,?_⟩
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    obtain ⟨a,z,rfl⟩ := h.1 _ hx
    exact ⟨a,z,rfl,(mem a z).mp hx⟩
  · rintro ⟨a,z,rfl,hz⟩
    exact (mem a z).mpr hz

/-- Explicit parameters for the entire fibre. The monic divisor includes
1, giving the unrestricted compatible algebra. -/
structure Point (p : k[X]) (o : ι) where
  divisor : k[X]
  weights : ι → AdjoinRoot divisor
  velocity : AdjoinRoot divisor
  valid : Parameters p divisor o weights velocity

def law (x : Point p o) : {A : Subalgebra k (Branches k ι) // Proper p A} :=
  ⟨realization x.valid,proper x.valid⟩

theorem bijective (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (o : ι) :
    Function.Bijective (law (p := p) (o := o)) := by
  constructor
  · rintro ⟨g,u,v,h⟩ ⟨b,w,s,h'⟩ e
    have eq : realization h = realization h' := congrArg Subtype.val e
    have he := unique_divisor hp h h' eq
    subst b
    obtain ⟨rfl,rfl⟩ := unique_parameters hp h h' eq
    rfl
  · rintro ⟨A,h⟩
    obtain ⟨g,u,v,h',rfl⟩ := represents hp hn h o
    exact ⟨⟨g,u,v,h'⟩,rfl⟩

def classification (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (o : ι) :
    Point p o ≃ {A : Subalgebra k (Branches k ι) // Proper p A} :=
  Equiv.ofBijective law (bijective hp hn o)

end
end HTGeometry.ConstraintRelativity.Contact
