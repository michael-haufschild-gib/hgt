import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactMemory

/-!
# The number of extensions of a law and the memory of a detector

Retain the entire joint law up to a smaller divisor q and choose a
larger g on the same support. The lifts are parametrized by independently
lifting n−1 coefficients. This leaves (n−1)(deg g−deg q) free scalars.
For contact at a single point this is exactly the increase in minimum
detector dimension. The count concerns distinct embedded subalgebras,
with the branch coordinates fixed.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

variable {p g q : k[X]} {o : ι} {u : ι → AdjoinRoot q} {v : AdjoinRoot q}

theorem project_onto (hd : q ∣ g) : Function.Surjective (project hd) := by
  intro x
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk g a,project_mk hd a⟩

/-- When no new support appears, every lift of a unit stays a unit. -/
theorem lift_unit (hd : q ∣ g) {N : ℕ} (hr : g ∣ q^N)
    {x : AdjoinRoot g} (hu : IsUnit (project hd x)) : IsUnit x := by
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  obtain ⟨y,rfl⟩ := project_onto hd a
  have he : IsNilpotent (1-x*y) := by
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (1-x*y)
    have h0 := congrArg (project hd) hb
    rw [project_mk,map_sub,map_mul,map_one,ha,sub_self,AdjoinRoot.mk_eq_zero] at h0
    exact ⟨N,by rw [← hb,← map_pow,AdjoinRoot.mk_eq_zero];exact hr.trans (pow_dvd_pow_of_dvd h0 N)⟩
  have hh := he.isUnit_one_sub
  rw [sub_sub_cancel] at hh
  obtain ⟨z,hz⟩ := hh.exists_right_inv
  exact IsUnit.of_mul_eq_one (y*z) (by rw [← mul_assoc,hz])

abbrev Other (o : ι) := {i : ι // i ≠ o}

namespace Coordinates

/-- Reserve one nonreference slot for the velocity. The other slots
keep their relative weights. -/
def encode (j : Other o) (w : ι → AdjoinRoot g) (s : AdjoinRoot g) (i : Other o) :=
  if i.val = j.val then s else w i.val

def provisional (j : Other o) (a : Other o → AdjoinRoot g) (i : ι) :=
  if h : i = o then 1 else if i = j.val then 0 else a ⟨i,h⟩

def decode (p : k[X]) (j : Other o) (a : Other o → AdjoinRoot g) :=
  provisional j a + Pi.single j.val
    (a j * AdjoinRoot.mk g (derivative p) - ∑ i, provisional j a i)

theorem normalized (p : k[X]) (j : Other o) (a : Other o → AdjoinRoot g) :
    decode p j a o = 1 := by
  simp [decode,provisional,Pi.single_eq_of_ne (Ne.symm j.property)]

theorem summed (p : k[X]) (j : Other o) (a : Other o → AdjoinRoot g) :
    (∑ i, decode p j a i) = a j * AdjoinRoot.mk g (derivative p) := by
  rw [decode]
  simp only [Pi.add_apply,Finset.sum_add_distrib,Finset.sum_pi_single',Finset.mem_univ,if_true]
  exact add_sub_cancel _ _

theorem encoded (p : k[X]) (j : Other o) (a : Other o → AdjoinRoot g) :
    encode j (decode p j a) (a j) = a := by
  funext i
  by_cases h : i.val = j.val
  · have e := Subtype.ext h
    subst i
    simp [encode]
  · simp [encode,h,decode,provisional,i.property]

theorem determined (j : Other o) {x y : ι → AdjoinRoot g}
    {a b : AdjoinRoot g} (hx : x o = 1) (hy : y o = 1)
    (hs : (∑ i, x i) = a * AdjoinRoot.mk g (derivative p))
    (ht : (∑ i, y i) = b * AdjoinRoot.mk g (derivative p))
    (he : encode j x a = encode j y b) : x = y ∧ a = b := by
  have hab : a = b := by simpa [encode] using congrFun he j
  have hof (i : ι) (hi : i ≠ j.val) : x i = y i := by
    by_cases h : i = o
    · rw [h,hx,hy]
    · simpa [encode,hi] using congrFun he ⟨i,h⟩
  refine ⟨funext fun i => ?_,hab⟩
  by_cases hi : i = j.val
  · subst i
    have hh := hs.trans (by rw [hab,ht] : a * AdjoinRoot.mk g (derivative p) = ∑ i, y i)
    have hj := Finset.mem_univ j.val
    rw [← Finset.add_sum_erase _ x hj,← Finset.add_sum_erase _ y hj,
      Finset.sum_congr rfl (fun i hi => hof i (Finset.mem_erase.mp hi).1)] at hh
    exact add_right_cancel hh
  · exact hof i hi

omit [Fintype ι] in
theorem encoded_project (hd : q ∣ g) (j : Other o)
    (x : ι → AdjoinRoot g) (y : AdjoinRoot g) :
    encode j (project hd ∘ x) (project hd y) = project hd ∘ encode j x y := by
  funext i
  simp only [encode,Function.comp_apply]
  split <;> rfl

/-- The data in the fibre are k-algebras with fixed monic divisor
whose image at the earlier precision is exactly the prescribed law. -/
abbrev Fibre (g : k[X]) (h : Parameters p q o u v) :=
  {A : Subalgebra k (Branches k ι) //
    (∃ (w : ι → AdjoinRoot g) (s : AdjoinRoot g)
        (h' : Parameters p g o w s), A = realization h') ∧
    A.toSubmodule ⊔ multiples ι (p*q) = (realization h).toSubmodule}

abbrev Choices (hd : q ∣ g) (j : Other o) (u : ι → AdjoinRoot q) (v : AdjoinRoot q) :=
  {a : Other o → AdjoinRoot g // project hd ∘ a = encode j u v}

variable {hd : q ∣ g} {j : Other o}

theorem goes_to (h : Parameters p q o u v) (a : Choices hd j u v) :
    project hd ∘ decode p j a.val = u ∧ project hd (a.val j) = v := by
  have he := congrArg (project hd) (summed p j a.val)
  rw [map_sum,map_mul,project_mk] at he
  apply determined (p := p) j _ h.2.2.1 he h.2.2.2.2
  · exact (encoded_project hd j (decode p j a.val) (a.val j)).trans
      ((congrArg (fun z => project hd ∘ z) (encoded p j a.val)).trans a.property)
  · rw [normalized,map_one]

theorem valid (h : Parameters p q o u v) (hg : g.Monic) (hp : g ∣ p)
    {N : ℕ} (hr : g ∣ q^N) (a : Choices hd j u v) :
    Parameters p g o (decode p j a.val) (a.val j) := by
  refine ⟨hg,hp,normalized _ _ _,fun i => lift_unit hd hr ?_,summed _ _ _⟩
  rw [show project hd (decode p j a.val i) = u i from congrFun (goes_to h a).1 i]
  exact h.2.2.2.1 i

/-- Each choice of n−1 lifts gives a law reducing to the given one. -/
def liftLaw (h : Parameters p q o u v) (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (hg : g.Monic) (hgp : g ∣ p) {N : ℕ} (hr : g ∣ q^N) (a : Choices hd j u v) :
    Fibre g h := by
  have H := valid h hg hgp hr a
  refine ⟨realization H,⟨_,_,H,rfl⟩,?_⟩
  rw [reduced_law hp hn H h.1 hd]
  apply SetLike.ext
  intro x
  change (∃ f z, x = tuple p f z ∧
    defect (project hd ∘ decode p j a.val) (project hd (a.val j)) f z = 0) ↔
      ∃ f z, x = tuple p f z ∧ defect u v f z = 0
  rw [(goes_to h a).1,(goes_to h a).2]

theorem bijective (h : Parameters p q o u v) (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g) {N : ℕ} (hr : g ∣ q^N) (j : Other o) :
    Function.Bijective (liftLaw (hd := hd) (j := j) h hp hn hg hgp hr) := by
  constructor
  · intro a b he
    have eq := unique_parameters hp (valid h hg hgp hr a) (valid h hg hgp hr b)
      (congrArg Subtype.val he)
    apply Subtype.ext
    exact (encoded p j a.val).symm.trans ((congrArg₂ (encode j) eq.1 eq.2).trans
      (encoded p j b.val))
  · rintro ⟨A,⟨x,y,H,rfl⟩,ha⟩
    rw [reduced_law hp hn H h.1 hd] at ha
    have e : realization (H.lower h.1 hd) = realization h :=
      SetLike.ext fun _ => SetLike.ext_iff.mp ha _
    obtain ⟨he,hv⟩ := unique_parameters hp (H.lower h.1 hd) h e
    have hl : project hd ∘ encode j x y = encode j u v := by
      rw [← encoded_project,he,hv]
    let a : Choices hd j u v := ⟨encode j x y,hl⟩
    have H' := valid h hg hgp hr a
    have eq := determined (p := p) j H'.2.2.1 H.2.2.1 H'.2.2.2.2 H.2.2.2.2
      (show encode j (decode p j a.val) (a.val j) = encode j x y from encoded p j a.val)
    refine ⟨a,Subtype.ext ?_⟩
    apply SetLike.ext
    intro w
    change (∃ f z, w = tuple p f z ∧ defect (decode p j a.val) (a.val j) f z = 0) ↔
      ∃ f z, w = tuple p f z ∧ defect x y f z = 0
    rw [eq.1,eq.2]

abbrev Directions (hd : q ∣ g) (o : ι) := Other o → LinearMap.ker (project hd).toLinearMap

/-- Translating a tuple of arbitrary initial lifts parametrizes all lifts. -/
def translate (hd : q ∣ g) (j : Other o) (u : ι → AdjoinRoot q) (v : AdjoinRoot q) :
    Directions hd o ≃ Choices hd j u v := by
  let a := fun i => Classical.choose (project_onto hd (encode j u v i))
  have ha (i) : project hd (a i) = encode j u v i :=
    Classical.choose_spec (project_onto hd (encode j u v i))
  refine
    { toFun := fun z => ⟨fun i => a i + (z i).val,?_⟩
      invFun := fun b i => ⟨b.val i - a i,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · funext i
    rw [Function.comp_apply,map_add,ha,
      show project hd (z i).val = 0 from (z i).property,add_zero]
  · change project hd (b.val i - a i) = 0
    rw [map_sub,ha,show project hd (b.val i) = _ from congrFun b.property i,sub_self]
  · intro z
    funext i
    apply Subtype.ext
    exact add_sub_cancel_left _ _
  · intro b
    apply Subtype.ext
    funext i
    exact add_sub_cancel _ _

/-- No quotient by changes of coordinates is taken in this description. -/
def fibre (h : Parameters p q o u v) (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g) {N : ℕ} (hr : g ∣ q^N) (j : Other o) :
    Directions hd o ≃ Fibre g h :=
  (translate hd j u v).trans (Equiv.ofBijective _ (bijective h hp hn hg hgp hd hr j))

omit [Fintype ι] [DecidableEq ι] in
theorem kernel_dimension (hd : q ∣ g) (hq : q ≠ 0) (hg : g ≠ 0) :
    finrank k (LinearMap.ker (project hd).toLinearMap) = g.natDegree - q.natDegree := by
  haveI := (AdjoinRoot.powerBasis hg).finite
  have e := (project hd).toLinearMap.finrank_range_add_finrank_ker
  have hf : Function.Surjective (project hd).toLinearMap := project_onto hd
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,
    (AdjoinRoot.powerBasis hq).finrank,AdjoinRoot.powerBasis_dim,
    (AdjoinRoot.powerBasis hg).finrank,AdjoinRoot.powerBasis_dim] at e
  omega

theorem dimension (hd : q ∣ g) (hq : q ≠ 0) (hg : g ≠ 0) (o : ι) :
    finrank k (Directions hd o) = (Fintype.card ι - 1) * (g.natDegree - q.natDegree) := by
  haveI := (AdjoinRoot.powerBasis hg).finite
  have h : Fintype.card (Other o) = Fintype.card ι - 1 := by
    exact (Fintype.card_subtype_compl (· = o)).trans (by rw [Fintype.card_subtype_eq])
  unfold Directions
  rw [Module.finrank_pi_fintype]
  simp only [kernel_dimension hd hq hg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,h]

/-- The number of embedded joint algebras at the new precision. -/
theorem count [Finite k] (h : Parameters p q o u v) (hp : p ≠ 0)
    (hn : 2 < Fintype.card ι) (hg : g.Monic) (hgp : g ∣ p)
    (hd : q ∣ g) {N : ℕ} (hr : g ∣ q^N) :
    Nat.card (Fibre g h) =
      (Nat.card k)^((Fintype.card ι - 1) * (g.natDegree - q.natDegree)) := by
  obtain ⟨j,hj⟩ := another hn o
  haveI := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have e := (Module.finBasisOfFinrankEq k (Directions hd o)
    (dimension hd h.1.ne_zero hg.ne_zero o)).equivFun
  rw [← Nat.card_congr (fibre h hp hn hg hgp hd hr ⟨j,hj⟩),
    Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin]

/-- A field coordinate for each additional state needed between the
old and new last coefficients. -/
theorem layers {d r s : ℕ} {x : ι → AdjoinRoot ((X : k[X])^r)}
    {a : AdjoinRoot ((X : k[X])^r)} (h : Parameters (X^d) (X^r) o x a)
    (hn : 2 < Fintype.card ι) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ d) :
    Nonempty ((Fin ((d + (Fintype.card ι - 1)*s) - (d + (Fintype.card ι - 1)*r)) → k) ≃
      Fibre ((X : k[X])^s) h) := by
  obtain ⟨j,hj⟩ := another hn o
  have hr' : (X : k[X])^s ∣ (X^r)^s := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hr)
  have hd := pow_dvd_pow (X : k[X]) hrs
  have hg := monic_X_pow (R := k) s
  haveI := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have he := dimension hd h.1.ne_zero hg.ne_zero o
  rw [natDegree_X_pow,natDegree_X_pow] at he
  have eq : (d + (Fintype.card ι - 1)*s) - (d + (Fintype.card ι - 1)*r) =
      (Fintype.card ι - 1)*(s-r) := by rw [Nat.mul_sub];omega
  rw [eq]
  refine ⟨(Module.finBasisOfFinrankEq k (Directions hd o) he).equivFun.toEquiv.symm.trans ?_⟩
  exact fibre h (monic_X_pow _).ne_zero hn hg (pow_dvd_pow _ hs) hd hr' ⟨j,hj⟩

end Coordinates
end
end HTGeometry.ConstraintRelativity.Contact
