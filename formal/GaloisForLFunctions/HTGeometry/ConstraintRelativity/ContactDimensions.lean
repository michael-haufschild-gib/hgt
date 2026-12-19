import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactSymmetry
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.StateProfile

/-!
# The dimensions of a contact law

Let C consist of tuples congruent modulo p, and let A be a joint law
of divisor g. Write J(q) for the independent changes divisible by p q.
For any monic q dividing g, reducing the parameters modulo q gives
exactly A + J(q). The remaining discrepancy on C has dimension deg q.
The image of A modulo J(q) has dimension deg p + (n−1) deg q.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module Continuation RelativeDuality
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}
  {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

variable {q : k[X]}

/-- A common precision on every branch. -/
def multiples (ι : Type*) (p : k[X]) : Submodule k (Branches k ι) where
  carrier := {x | ∀ i, p ∣ x i}
  zero_mem' _ := dvd_zero _
  add_mem' h g i := dvd_add (h i) (g i)
  smul_mem' a x hx i := by
    rw [Pi.smul_apply,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hx i) _

theorem multiples_ideal (ι : Type*) (p : k[X]) : RightIdeal (multiples ι p) :=
  fun _ hx y i => dvd_mul_of_dvd_left (hx i) (y i)

/-- The space of compatible inputs. -/
def compatible (ι : Type*) (p : k[X]) : Submodule k (Branches k ι) where
  carrier := {x | Compatible p x}
  zero_mem' := ⟨0,0,by funext i;simp [tuple]⟩
  add_mem' := by
    rintro _ _ ⟨a,z,rfl⟩ ⟨b,w,rfl⟩
    refine ⟨a+b,z+w,?_⟩
    funext i
    simp only [tuple,Pi.add_apply];ring
  smul_mem' := by
    rintro c _ ⟨a,z,rfl⟩
    refine ⟨c • a,c • z,?_⟩
    funext i
    simp only [tuple,Pi.smul_apply,Algebra.smul_def];ring

omit [Fintype ι] [DecidableEq ι] in
theorem multiples_le : multiples ι p ≤ compatible ι p := by
  intro x hx
  change ∀ i, p ∣ x i at hx
  choose z hz using hx
  exact ⟨0,z,funext fun i => by rw [tuple,zero_add,hz]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Proper.le_compatible (ha : Proper p A) : A.toSubmodule ≤ compatible ι p :=
  fun x hx => ha.1 x hx

/-- Reduction between two specified precisions. -/
def project (h : q ∣ g) : AdjoinRoot g →ₐ[k] AdjoinRoot q :=
  Ideal.Quotient.liftₐ (Ideal.span {g}) (AdjoinRoot.mkₐ q) (by
    intro a ha
    exact AdjoinRoot.mk_eq_zero.mpr (h.trans (Ideal.mem_span_singleton.mp ha)))

theorem project_mk (h : q ∣ g) (a : k[X]) :
    project h (AdjoinRoot.mk g a) = AdjoinRoot.mk q a := rfl

omit [DecidableEq ι] in
theorem Parameters.lower (h : Parameters p g o u v) (hq : q.Monic) (hd : q ∣ g) :
    Parameters p q o (project hd ∘ u) (project hd v) := by
  refine ⟨hq,hd.trans h.2.1,by rw [Function.comp_apply,h.2.2.1,map_one],
    fun i => (h.2.2.2.1 i).map (project hd),?_⟩
  have e := congrArg (project hd) h.2.2.2.2
  rw [map_sum,map_mul,project_mk] at e
  exact e

omit [DecidableEq ι] in
theorem lower_le (h : Parameters p g o u v) (hq : q.Monic) (hd : q ∣ g) :
    realization h ≤ realization (h.lower hq hd) := by
  rintro _ ⟨a,z,rfl,hz⟩
  refine ⟨a,z,rfl,?_⟩
  have he := congrArg (project hd) hz
  simp only [defect,map_add,map_mul,map_sum,project_mk,map_zero] at he
  exact he

omit [DecidableEq ι] in
theorem all_multiple (h : Parameters p g o u v) :
    multiples ι (p*g) ≤ (realization h).toSubmodule := by
  intro x hx
  change ∀ i, p*g ∣ x i at hx
  choose z hz using hx
  refine ⟨0,fun i => g * z i,?_,?_⟩
  · funext i;rw [hz,tuple,zero_add,mul_assoc]
  · simp [defect]

theorem reduced_law (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (h : Parameters p g o u v)
    (hq : q.Monic) (hd : q ∣ g) :
    (realization h).toSubmodule ⊔ multiples ι (p*q) =
      (realization (h.lower hq hd)).toSubmodule := by
  let h' := h.lower hq hd
  have ha : (realization h).toSubmodule ≤ (realization h').toSubmodule :=
    fun _ hx => lower_le h hq hd hx
  refine le_antisymm (sup_le ha (all_multiple h')) ?_
  intro x hx
  obtain ⟨b,hb⟩ := (proper h).correct ((proper h').1 x hx) o (another hn o)
  have hz : spike p o b ∈ realization h' := by
    simpa only [sub_sub_cancel] using (realization h').sub_mem hx (ha hb)
  obtain ⟨c,hc⟩ := (mem_spike h' hp o b).mp hz
  have he : spike p o b ∈ multiples ι (p*q) := by
    intro i
    by_cases hi : i = o
    · rw [hi,spike,Pi.single_eq_same,hc,← mul_assoc];exact dvd_mul_right _ _
    · rw [spike,Pi.single_eq_of_ne hi];exact dvd_zero _
  exact Submodule.mem_sup.mpr ⟨_,hb,_,he,sub_add_cancel _ _⟩

section Dimensions
variable {B : Type*} [AddCommGroup B] [Module k B]

/-- Count the independent values of U modulo N. -/
def size (U N : Submodule k B) := finrank k (U ⧸ N.submoduleOf U)

def mapped (U N : Submodule k B) :
    (U ⧸ N.submoduleOf U) ≃ₗ[k] (U.map N.mkQ) := by
  let L := N.mkQ.comp U.subtype
  have hk : LinearMap.ker L = N.submoduleOf U := by
    rw [show L = N.mkQ.comp U.subtype from rfl,LinearMap.ker_comp,Submodule.ker_mkQ]
    rfl
  have hr : LinearMap.range L = U.map N.mkQ := by
    rw [show L = N.mkQ.comp U.subtype from rfl,LinearMap.range_comp,U.range_subtype]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans L.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ hr)

theorem size_formula (U N : Submodule k B) [FiniteDimensional k (B ⧸ N)] :
    finrank k (B ⧸ (U ⊔ N)) + size U N = finrank k (B ⧸ N) := by
  have hh := (U.map N.mkQ).finrank_quotient_add_finrank
  have e := Submodule.quotientQuotientEquivQuotient N (U ⊔ N) le_sup_right
  have he : (U ⊔ N).map N.mkQ = U.map N.mkQ := by
    rw [Submodule.map_sup]
    have hn : N.map N.mkQ = ⊥ := by
      apply le_bot_iff.mp
      rintro _ ⟨a,ha,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero N).mpr ha
    rw [hn,sup_bot_eq]
  rw [size,(mapped U N).finrank_eq,← e.finrank_eq,he]
  exact hh

/-- A polynomial parametrizing all values of U modulo N, with ambiguity
generated by g, identifies the quotient with k[X]/(g). -/
def quotientFrom (U N : Submodule k B) (f : k[X] →ₗ[k] U)
    (hs : ∀ x : U, ∃ a, (x : B) - (f a : B) ∈ N)
    (hk : ∀ a, (f a : B) ∈ N ↔ g ∣ a) :
    (U ⧸ N.submoduleOf U) ≃ₗ[k] AdjoinRoot g := by
  let F := (N.submoduleOf U).mkQ.comp f
  have hf : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := (N.submoduleOf U).mkQ_surjective y
    obtain ⟨a,ha⟩ := hs x
    exact ⟨a,((Submodule.Quotient.eq _).mpr (show x - f a ∈ N.submoduleOf U from ha)).symm⟩
  let G := (AdjoinRoot.mkₐ g).toLinearMap
  have hg : Function.Surjective G := AdjoinRoot.mk_surjective
  have he : LinearMap.ker F = LinearMap.ker G := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change (N.submoduleOf U).mkQ (f a) = 0 ↔ AdjoinRoot.mk g a = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,AdjoinRoot.mk_eq_zero]
    exact hk _
  exact ((F.quotKerEquivOfSurjective hf).symm.trans
    (Submodule.quotEquivOfEq _ _ he)).trans (G.quotKerEquivOfSurjective hg)

end Dimensions

def allJets (ι : Type*) (p : k[X]) :
    (Branches k ι ⧸ multiples ι p) ≃ₗ[k] (ι → AdjoinRoot p) := by
  let F : Branches k ι →ₗ[k] (ι → AdjoinRoot p) :=
    LinearMap.pi (fun i => (AdjoinRoot.mkₐ p).toLinearMap.comp
      (LinearMap.proj (φ := fun _ : ι => k[X]) i))
  have hs : Function.Surjective F := by
    intro y
    choose x hx using fun i => AdjoinRoot.mk_surjective (y i)
    exact ⟨x,funext hx⟩
  have e : multiples ι p = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker]
    change (∀ i, p ∣ x i) ↔ (fun i => AdjoinRoot.mk p (x i)) = 0
    rw [funext_iff]
    simp only [Pi.zero_apply,AdjoinRoot.mk_eq_zero]
  exact (Submodule.quotEquivOfEq _ _ e).trans (F.quotKerEquivOfSurjective hs)

theorem jets (ι : Type*) [Fintype ι] (hp : p ≠ 0) :
    FiniteDimensional k (Branches k ι ⧸ multiples ι p) ∧
      finrank k (Branches k ι ⧸ multiples ι p) = Fintype.card ι * p.natDegree := by
  haveI := (AdjoinRoot.powerBasis hp).finite
  refine ⟨(allJets ι p).symm.finiteDimensional,?_⟩
  rw [(allJets ι p).finrank_eq,Module.finrank_pi_fintype]
  simp only [(AdjoinRoot.powerBasis hp).finrank,AdjoinRoot.powerBasis_dim,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The common reduction is the only datum up to precision p. -/
def common (o : ι) (p : k[X]) :
    (compatible ι p ⧸ (multiples ι p).submoduleOf (compatible ι p)) ≃ₗ[k] AdjoinRoot p := by
  let L : k[X] →ₗ[k] compatible ι p :=
    { toFun := fun a => ⟨diag ι a,compatible_diag p a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply quotientFrom _ _ L
  · rintro ⟨x,a,z,rfl⟩
    refine ⟨a,fun i => ⟨z i,?_⟩⟩
    change a + p * z i - a = _
    ring
  · intro a
    exact ⟨fun h => h o,fun h _ => h⟩

omit [DecidableEq ι] in
theorem codim_compatible (o : ι) (hp : p ≠ 0) :
    finrank k (Branches k ι ⧸ compatible ι p) + p.natDegree =
      Fintype.card ι * p.natDegree := by
  haveI := (jets ι hp).1
  have he := size_formula (compatible ι p) (multiples ι p)
  rwa [sup_eq_left.mpr multiples_le,size,(common o p).finrank_eq,
    (AdjoinRoot.powerBasis hp).finrank,AdjoinRoot.powerBasis_dim,(jets ι hp).2] at he

/-- Any one branch supplies all discrepancies, with ambiguity exactly g. -/
def missing (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (h : Parameters p g o u v) :
    (compatible ι p ⧸ (realization h).toSubmodule.submoduleOf (compatible ι p)) ≃ₗ[k]
      AdjoinRoot g := by
  let L : k[X] →ₗ[k] compatible ι p :=
    { toFun := fun a => ⟨spike p o a,compatible_spike p o a⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change spike p o (x+y) = spike p o x + spike p o y
        rw [spike,spike,spike,mul_add,Pi.single_add]
      map_smul' := by
        intro r x
        apply Subtype.ext
        change spike p o (r • x) = r • spike p o x
        rw [spike,spike,mul_smul_comm,Pi.single_smul] }
  exact quotientFrom _ _ L (fun x => (proper h).correct x.property o (another hn o))
    (mem_spike h hp o)

theorem codim_law (hp : p ≠ 0) (hn : 2 < Fintype.card ι) (h : Parameters p g o u v) :
    FiniteDimensional k (Branches k ι ⧸ (realization h).toSubmodule) ∧
      finrank k (Branches k ι ⧸ (realization h).toSubmodule) =
        (Fintype.card ι - 1) * p.natDegree + g.natDegree := by
  haveI := (jets ι (mul_ne_zero hp h.1.ne_zero)).1
  haveI hf := Module.Finite.of_surjective (Submodule.factor (all_multiple h))
    (Submodule.factor_surjective (all_multiple h))
  refine ⟨hf,?_⟩
  have e := size_formula (compatible ι p) (realization h).toSubmodule
  rw [sup_eq_left.mpr (proper h).le_compatible,size,(missing hp hn h).finrank_eq,
    (AdjoinRoot.powerBasis h.1.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at e
  have he := codim_compatible o hp
  rw [Nat.sub_mul,one_mul]
  omega

/-- Cutting a law at any divisor of its missing quotient changes both
ranks in a prescribed ratio. -/
theorem image_dimension (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p g o u v) (hq : q.Monic) (hd : q ∣ g) :
    FiniteDimensional k (realization h ⧸ cut (realization h) (multiples ι (p*q))) ∧
      finrank k (realization h ⧸ cut (realization h) (multiples ι (p*q))) =
        p.natDegree + (Fintype.card ι - 1) * q.natDegree := by
  haveI := (jets ι (mul_ne_zero hp hq.ne_zero)).1
  refine ⟨(mapped (realization h).toSubmodule (multiples ι (p*q))).symm.finiteDimensional,?_⟩
  change size (realization h).toSubmodule (multiples ι (p*q)) = _
  have e := size_formula (realization h).toSubmodule (multiples ι (p*q))
  rw [reduced_law hp hn h hq hd,(codim_law hp hn (h.lower hq hd)).2,
    (jets ι (mul_ne_zero hp hq.ne_zero)).2,natDegree_mul hp hq.ne_zero,mul_add] at e
  have ep : (Fintype.card ι - 1) * p.natDegree + p.natDegree =
      Fintype.card ι * p.natDegree := by
    rw [← Nat.succ_mul, show (Fintype.card ι - 1).succ = Fintype.card ι by omega]
  have eq : (Fintype.card ι - 1) * q.natDegree + q.natDegree =
      Fintype.card ι * q.natDegree := by
    rw [← Nat.succ_mul, show (Fintype.card ι - 1).succ = Fintype.card ι by omega]
  omega

/-- At precision q, exactly deg q coordinates on the compatible space
remain to be distinguished. -/
theorem restricted_dimension (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p g o u v) (hq : q.Monic) (hd : q ∣ g) :
    let N := ((realization h).toSubmodule ⊔ multiples ι (p*q)).submoduleOf (compatible ι p)
    FiniteDimensional k (compatible ι p ⧸ N) ∧ finrank k (compatible ι p ⧸ N) = q.natDegree := by
  rw [reduced_law hp hn h hq hd]
  have e := missing hp hn (h.lower hq hd)
  haveI := (AdjoinRoot.powerBasis hq.ne_zero).finite
  exact ⟨e.symm.finiteDimensional,e.finrank_eq.trans
    ((AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero))⟩

end
end HTGeometry.ConstraintRelativity.Contact
