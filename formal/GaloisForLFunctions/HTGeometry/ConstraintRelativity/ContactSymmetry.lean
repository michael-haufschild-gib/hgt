import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactClassification

/-!
# Which hidden laws respect all permutations of the branches?

A symmetric law forces equal unit weights. At fixed divisor its
existence is exactly divisibility of the branch count by the derivative
of the contact modulo that divisor. In particular, when the contact is
X^d with d at least two, a strict symmetric law exists precisely if the
branch count vanishes in the coefficient field.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}
  {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

def Invariant (A : Subalgebra k (Branches k ι)) :=
  ∀ e : Equiv.Perm ι, ∀ x ∈ A, x ∘ e ∈ A

def Strict (p : k[X]) (A : Subalgebra k (Branches k ι)) :=
  ∃ x, Compatible p x ∧ x ∉ A

theorem transfer (hn : 2 < Fintype.card ι) (h : Proper p A) (hi : Invariant A)
    (o i : ι) : spike p i 1 - spike p o 1 ∈ A := by
  by_cases he : i = o
  · rw [he,sub_self]; exact A.zero_mem
  obtain ⟨j,hjo,hji⟩ := third hn o i
  obtain ⟨x,hx,e⟩ := h.2 _ (compatible_spike p i 1) j
  have eq : spike p i 1 - spike p o 1 = x - x ∘ Equiv.swap i o := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [e _ hji.symm,e _ hjo.symm,spike,Pi.single_eq_of_ne he,Pi.single_eq_of_ne (Ne.symm he)]
    by_cases hl' : l = o
    · subst l
      simp [e _ hji.symm,e _ hjo.symm,spike,Pi.single_eq_of_ne (Ne.symm he)]
    · simp [spike,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl',
        Equiv.swap_apply_of_ne_of_ne hl hl']
  rw [eq]
  exact A.sub_mem hx (hi _ x hx)

theorem invariant_iff (h : Parameters p g o u v) (hp : p ≠ 0)
    (hn : 2 < Fintype.card ι) :
    Invariant (realization h) ↔ ∀ i, u i = 1 := by
  constructor
  · intro hh i
    have ht := transfer hn (proper h) hh o i
    rw [spike_eq,correct_iff h hp,defect_spike,h.2.2.1,map_one,mul_one,one_mul] at ht
    exact ht
  · intro hu e
    rintro _ ⟨a,z,rfl,hz⟩
    refine ⟨a,z ∘ e,rfl,?_⟩
    simp only [defect,hu,one_mul,Function.comp_apply] at hz ⊢
    rw [Equiv.sum_comp e (fun i => AdjoinRoot.mk g (z i))]
    exact hz

theorem strict_iff (h : Parameters p g o u v) (hp : p ≠ 0) :
    Strict p (realization h) ↔ ¬ g ∣ 1 := by
  constructor
  · rintro ⟨_,⟨a,z,rfl⟩,ht⟩ hg
    apply ht
    rw [mem_realization h hp]
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (defect u v a z)
    rw [← hb,AdjoinRoot.mk_eq_zero]
    exact hg.trans (one_dvd _)
  · intro he
    exact ⟨_,compatible_spike p o 1,mt (mem_spike h hp o 1).mp he⟩

theorem symmetric_divisor (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (o : ι)
    (hg : g.Monic) (hd : g ∣ p) :
    (∃ (u : ι → AdjoinRoot g) (v : AdjoinRoot g) (h : Parameters p g o u v),
        Invariant (realization h)) ↔
      AdjoinRoot.mk g (derivative p) ∣ (Fintype.card ι : AdjoinRoot g) := by
  constructor
  · rintro ⟨u,v,h,hi⟩
    have hu := (invariant_iff h hp hn).mp hi
    refine ⟨v,?_⟩
    simpa only [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      h.2.2.2.2.trans (mul_comm _ _)
  · rintro ⟨v,hv⟩
    have h : Parameters p g o (fun _ => 1) v := by
      refine ⟨hg,hd,rfl,fun _ => isUnit_one,?_⟩
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
        hv.trans (mul_comm _ _)
    exact ⟨_,v,h,(invariant_iff h hp hn).mpr (fun _ => rfl)⟩

theorem hidden_symmetric (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (o : ι) :
    (∃ A : Subalgebra k (Branches k ι), Proper p A ∧ Invariant A ∧ Strict p A) ↔
      ∃ g : k[X], g.Monic ∧ g ∣ p ∧ ¬g ∣ 1 ∧
        AdjoinRoot.mk g (derivative p) ∣ (Fintype.card ι : AdjoinRoot g) := by
  constructor
  · rintro ⟨A,ha,hi,hs⟩
    obtain ⟨g,u,v,h,rfl⟩ := represents hp hn ha o
    exact ⟨g,h.1,h.2.1,(strict_iff h hp).mp hs,
      (symmetric_divisor hp hn o h.1 h.2.1).mp ⟨u,v,h,hi⟩⟩
  · rintro ⟨g,hg,hd,he,hh⟩
    obtain ⟨u,v,h,hi⟩ := (symmetric_divisor hp hn o hg hd).mpr hh
    exact ⟨_,proper h,hi,(strict_iff h hp).mpr he⟩

omit [Fintype ι] [DecidableEq ι] in
theorem power_divisor {d : ℕ} (hg : g.Monic) (hd : g ∣ X^d) :
    ∃ r ≤ d, g = X^r := by
  obtain ⟨r,hr,ha⟩ := (dvd_prime_pow prime_X d).mp hd
  exact ⟨r,hr,eq_of_monic_of_associated hg (monic_X_pow r) ha⟩

/-- A strict law invariant under relabelling exists at a multiple
contact exactly when the number of labels vanishes in the field. -/
theorem symmetric_contact (k : Type*) [Field k] (hn : 2 < Fintype.card ι)
    {d : ℕ} (hd : 2 ≤ d) :
    (∃ A : Subalgebra k (Branches k ι), Proper (X^d) A ∧ Invariant A ∧ Strict (X^d) A) ↔
      (Fintype.card ι : k) = 0 := by
  obtain ⟨o,_,_,_⟩ := Fintype.two_lt_card_iff.mp hn
  rw [hidden_symmetric (monic_X_pow d).ne_zero hn o]
  have hD : (X : k[X]) ∣ derivative (X^d) := by
    rw [derivative_X_pow]
    have he : (X : k[X]) ∣ X^(d-1) := by
      simpa only [pow_one] using pow_dvd_pow (X : k[X]) (show 1 ≤ d-1 by omega)
    exact dvd_mul_of_dvd_right he _
  constructor
  · rintro ⟨g,hg,hp,hg1,w,hw⟩
    obtain ⟨r,hr,rfl⟩ := power_divisor hg hp
    have hpos : 1 ≤ r := by
      by_contra! h
      rw [show r = 0 from by omega,pow_zero] at hg1
      exact hg1 dvd_rfl
    have hx : (X : k[X]) ∣ X^r := by simpa only [pow_one] using pow_dvd_pow (X : k[X]) hpos
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective w
    have heq : AdjoinRoot.mk ((X : k[X])^r) (C (Fintype.card ι : k)) =
        AdjoinRoot.mk (X^r) (derivative (X^d)*a) := by
      rw [C_eq_natCast,map_natCast,map_mul]
      exact hw
    have hdiv := hx.trans (AdjoinRoot.mk_eq_mk.mp heq)
    have hc := dvd_add hdiv (dvd_mul_of_dvd_left hD a)
    rw [sub_add_cancel,X_dvd_iff,coeff_C_zero] at hc
    exact hc
  · intro hc
    refine ⟨X,monic_X,?_,fun h => not_isUnit_X (isUnit_of_dvd_one h),?_⟩
    · simpa only [pow_one] using pow_dvd_pow (X : k[X]) (show 1 ≤ d by omega)
    · have hz := congrArg (algebraMap k (AdjoinRoot (X : k[X]))) hc
      rw [map_natCast,map_zero] at hz
      rw [hz]
      exact dvd_zero _

end
end HTGeometry.ConstraintRelativity.Contact
