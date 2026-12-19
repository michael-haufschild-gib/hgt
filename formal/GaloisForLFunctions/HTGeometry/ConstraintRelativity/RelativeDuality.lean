import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Finite memory and algebra quotients

Let A be a unital subalgebra of an associative k-algebra B. To detect a
response b outside A, one can take a linear quotient killing A on which
left multiplication by A is well-defined. Equivalently, take a quotient
of B by a right ideal in which b still lies outside the image of A.
The least dimension of the first quotient is the least dimension of the
*image of A* in the second. Neither A nor B needs to be finite-dimensional.

The two constructions are the two radicals of the same bilinear form
(a,x) ↦ f(a x), with a in A and x in B.
-/

namespace HTGeometry.ConstraintRelativity.RelativeDuality
open Module Continuation
noncomputable section

variable {k B X Y : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- If a bilinear form factors through a finite quotient on one side,
its radical on the other side has at most the corresponding codimension. -/
private theorem dual_bound (p : X →ₗ[k] Y →ₗ[k] k) {N : Submodule k X}
    [FiniteDimensional k (X ⧸ N)] (h : N ≤ LinearMap.ker p) :
    FiniteDimensional k (Y ⧸ LinearMap.ker p.flip) ∧
    finrank k (Y ⧸ LinearMap.ker p.flip) ≤ finrank k (X ⧸ N) := by
  let q : Y →ₗ[k] Dual k (X ⧸ N) := (N.liftQ p h).flip
  have hk : LinearMap.ker p.flip = LinearMap.ker q := by
    ext y
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro e
      apply LinearMap.ext
      intro u
      obtain ⟨x,rfl⟩ := N.mkQ_surjective u
      exact LinearMap.congr_fun e x
    · intro e
      ext x
      exact LinearMap.congr_fun e (N.mkQ x)
  rw [hk]
  have e := q.quotKerEquivRange
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,?_⟩
  rw [e.finrank_eq]
  exact (Submodule.finrank_le (LinearMap.range q)).trans_eq Subspace.dual_finrank_eq

/-- The allowed operations are precisely all left multiplications by A. -/
def action (A : Subalgebra k B) (a : A) : Module.End k B := LinearMap.mul k B a

/-- A right ideal viewed as a linear subspace. -/
def RightIdeal (I : Submodule k B) : Prop := ∀ x ∈ I, ∀ y : B, x*y ∈ I

/-- Kernel of the restriction of B → B/I to A. -/
def cut (A : Subalgebra k B) (I : Submodule k B) : Submodule k A :=
  I.comap A.val.toLinearMap

/-- The full multiplication pairing of a scalar functional. -/
def pairing (f : B →ₗ[k] k) : B →ₗ[k] B →ₗ[k] k where
  toFun x := f.comp (LinearMap.mul k B x)
  map_add' x y := by
    ext z
    change f ((x+y)*z) = f (x*z) + f (y*z)
    rw [add_mul,map_add]
  map_smul' c x := by
    ext z
    change f ((c • x)*z) = c • f (x*z)
    rw [smul_mul_assoc,map_smul]

/-- Restriction in the first argument only. -/
def rows (A : Subalgebra k B) (f : B →ₗ[k] k) : A →ₗ[k] B →ₗ[k] k :=
  (pairing f).comp A.val.toLinearMap

theorem mem_pairing_ker (f : B →ₗ[k] k) (x : B) :
    x ∈ LinearMap.ker (pairing f) ↔ ∀ y : B, f (x*y) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h y => LinearMap.congr_fun h y,fun h => LinearMap.ext h⟩

theorem pairing_right (f : B →ₗ[k] k) : RightIdeal (LinearMap.ker (pairing f)) := by
  intro x hx y
  rw [mem_pairing_ker] at hx ⊢
  intro z
  rw [mul_assoc]
  exact hx _

theorem pairing_le (f : B →ₗ[k] k) : LinearMap.ker (pairing f) ≤ LinearMap.ker f := by
  intro x hx
  rw [mem_pairing_ker] at hx
  exact LinearMap.mem_ker.mpr (by simpa using hx 1)

theorem ker_rows (A : Subalgebra k B) (f : B →ₗ[k] k) :
    LinearMap.ker (rows A f) = cut A (LinearMap.ker (pairing f)) := rfl

theorem mem_flip_ker (A : Subalgebra k B) (f : B →ₗ[k] k) (x : B) :
    x ∈ LinearMap.ker (rows A f).flip ↔ ∀ a : A, f (a.val*x) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h a => LinearMap.congr_fun h a,fun h => LinearMap.ext h⟩

theorem flip_stable (A : Subalgebra k B) (f : B →ₗ[k] k) :
    Stable (action A) (LinearMap.ker (rows A f).flip) := by
  intro a x hx
  rw [mem_flip_ker] at hx ⊢
  intro c
  change f (c.val * (a.val*x)) = 0
  rw [← mul_assoc]
  exact hx (c*a)

private theorem separate {N : Submodule k B} {b : B} (hb : b ∉ N) :
    ∃ f : B →ₗ[k] k, N ≤ LinearMap.ker f ∧ f b ≠ 0 := by
  have h : N.mkQ b ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    exact hb
  obtain ⟨f,hf⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k (N.mkQ b)).mp h)
  refine ⟨f.comp N.mkQ,?_,hf⟩
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]

/-- Relative version with any initial A-stable space of invisible inputs. -/
theorem retains_iff_right_ideal (A : Subalgebra k B) (U : Submodule k B)
    (hU : Stable (action A) U) (b : B) (n : ℕ) :
    retains (action A) U b n ↔ ∃ I : Submodule k B,
      RightIdeal I ∧ b ∉ U ⊔ I ∧ FiniteDimensional k (A ⧸ cut A I) ∧
        finrank k (A ⧸ cut A I) ≤ n := by
  constructor
  · rintro ⟨N,hUN,hN,hb,hfin,hn⟩
    obtain ⟨f,hf,hfb⟩ := separate hb
    have hk : N ≤ LinearMap.ker (rows A f).flip := by
      intro x hx
      rw [mem_flip_ker]
      exact fun a => LinearMap.mem_ker.mp (hf (hN a x hx))
    have h := dual_bound (rows A f).flip hk
    rw [LinearMap.flip_flip,ker_rows] at h
    refine ⟨_,pairing_right f,?_,h.1,h.2.trans hn⟩
    exact fun e => hfb (LinearMap.mem_ker.mp ((sup_le (hUN.trans hf) (pairing_le f)) e))
  · rintro ⟨I,hI,hb,hfin,hn⟩
    obtain ⟨f,hf,hfb⟩ := separate hb
    have hk : cut A I ≤ LinearMap.ker (rows A f) := by
      intro a ha
      rw [ker_rows]
      change a.val ∈ LinearMap.ker (pairing f)
      rw [mem_pairing_ker]
      exact fun y => LinearMap.mem_ker.mp (hf (Submodule.mem_sup_right (hI a.val ha y)))
    have h := dual_bound (rows A f) hk
    refine ⟨_,?_,flip_stable A f,?_,h.1,h.2.trans hn⟩
    · intro x hx
      rw [mem_flip_ker]
      exact fun a => LinearMap.mem_ker.mp (hf (Submodule.mem_sup_left (hU a x hx)))
    · intro e
      apply hfb
      simpa using (mem_flip_ker A f b).mp e 1

/-- Two different minimizations, with the same feasible dimensions.
In the commutative case I ranges over ordinary algebra ideals. -/
theorem memory_iff_image (A : Subalgebra k B) (b : B) (n : ℕ) :
    retains (action A) A.toSubmodule b n ↔ ∃ I : Submodule k B,
      RightIdeal I ∧ b ∉ A.toSubmodule ⊔ I ∧ FiniteDimensional k (A ⧸ cut A I) ∧
        finrank k (A ⧸ cut A I) ≤ n :=
  retains_iff_right_ideal A _ (fun a _ hx => A.mul_mem a.property hx) b n

/-- The largest right ideal of B contained in A. In a commutative
extension this is the conductor. -/
def conductor (A : Subalgebra k B) : Submodule k B where
  carrier := {x | ∀ y : B, x*y ∈ A}
  zero_mem' y := by simp
  add_mem' := by
    intro x y h g z
    rw [add_mul]
    exact A.add_mem (h z) (g z)
  smul_mem' := by
    intro c x h y
    rw [smul_mul_assoc]
    exact A.smul_mem (h y) c

theorem conductor_right (A : Subalgebra k B) : RightIdeal (conductor A) := by
  intro x hx y z
  rw [mul_assoc]
  exact hx _

theorem conductor_le (A : Subalgebra k B) : conductor A ≤ A.toSubmodule := by
  intro x hx
  simpa using hx 1

/-- A maximal right ideal among the ones preserving a given discrepancy.
This need not be a maximal ideal of the algebra. -/
def MaximalFor (A : Subalgebra k B) (b : B) (I : Submodule k B) : Prop :=
  RightIdeal I ∧ b ∉ A.toSubmodule ⊔ I ∧ ∀ J, RightIdeal J →
    b ∉ A.toSubmodule ⊔ J → I ≤ J → J ≤ I

/-- Every such quotient is represented by a single multiplication pairing.
In the commutative case this supplies a nondegenerate associative pairing
on B/I. -/
theorem maximal_pairing (A : Subalgebra k B) (b : B) (I : Submodule k B)
    (hm : MaximalFor A b I) :
    ∃ f : B →ₗ[k] k, A.toSubmodule ≤ LinearMap.ker f ∧ f b ≠ 0 ∧
      I = LinearMap.ker (pairing f) := by
  obtain ⟨f,hf,hb⟩ := separate hm.2.1
  have ha := le_sup_left.trans hf
  have hi : I ≤ LinearMap.ker (pairing f) := by
    intro x hx
    rw [mem_pairing_ker]
    exact fun y => LinearMap.mem_ker.mp (hf (Submodule.mem_sup_right (hm.1 x hx y)))
  refine ⟨f,ha,hb,le_antisymm hi (hm.2.2 _ (pairing_right f) ?_ hi)⟩
  exact fun e => hb (LinearMap.mem_ker.mp ((sup_le ha (pairing_le f)) e))

theorem ker_responses (A : Subalgebra k B) (f : B →ₗ[k] k) :
    LinearMap.ker (responses (action A) f) = LinearMap.ker (rows A f).flip := by
  apply le_antisymm
  · intro x hx
    rw [mem_flip_ker]
    exact fun a => congrFun (LinearMap.mem_ker.mp hx) [a]
  · apply stable_ker_maximal (flip_stable A f)
    intro x hx
    rw [LinearMap.mem_ker]
    simpa using (mem_flip_ker A f x).mp hx 1

/-- For each individual readout the two codimensions agree whenever
the observer rank is finite. -/
theorem rank_eq_image (A : Subalgebra k B) (f : B →ₗ[k] k)
    [FiniteDimensional k (LinearMap.range (responses (action A) f))] :
    finrank k (LinearMap.range (responses (action A) f)) =
      finrank k (A ⧸ cut A (LinearMap.ker (pairing f))) := by
  have e := (responses (action A) f).quotKerEquivRange
  have h : FiniteDimensional k (B ⧸ LinearMap.ker (rows A f).flip) := by
    rw [← ker_responses]
    exact e.symm.finiteDimensional
  have hl := dual_bound (rows A f).flip le_rfl
  rw [LinearMap.flip_flip] at hl
  haveI := hl.1
  rw [← e.finrank_eq,ker_responses,← ker_rows]
  exact le_antisymm (dual_bound (rows A f) le_rfl).2 hl.2

/-- If every further reduction of B modulo its conductor erases b, *all*
readouts detecting b have the same right radical. -/
theorem forced_radical (A : Subalgebra k B) (b : B) (hm : MaximalFor A b (conductor A))
    (f : B →ₗ[k] k) (hf : A.toSubmodule ≤ LinearMap.ker f) (hb : f b ≠ 0) :
    LinearMap.ker (pairing f) = conductor A := by
  have h : conductor A ≤ LinearMap.ker (pairing f) := by
    intro x hx
    rw [mem_pairing_ker]
    exact fun y => LinearMap.mem_ker.mp (hf (hx y))
  refine le_antisymm (hm.2.2 _ (pairing_right f) ?_ h) h
  exact fun e => hb (LinearMap.mem_ker.mp ((sup_le hf (pairing_le f)) e))

/-- The sharp memory threshold is the dimension of the conductor quotient
of A. This equivalence also detects when the threshold is infinite. -/
theorem conductor_threshold (A : Subalgebra k B) (b : B) (hm : MaximalFor A b (conductor A))
    (n : ℕ) : retains (action A) A.toSubmodule b n ↔
      FiniteDimensional k (A ⧸ cut A (conductor A)) ∧
      finrank k (A ⧸ cut A (conductor A)) ≤ n := by
  rw [memory_iff_image]
  constructor
  · rintro ⟨I,hI,hb,hfin,hn⟩
    have hu : I ≤ I ⊔ conductor A := le_sup_left
    have hc : conductor A ≤ I ⊔ conductor A := le_sup_right
    have hi : I ≤ conductor A := by
      refine hu.trans (hm.2.2 _ ?_ ?_ hc)
      · intro x hx y
        obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
        rw [add_mul]
        exact Submodule.mem_sup.mpr ⟨_,hI p hp y,_,conductor_right A q hq y,rfl⟩
      · exact fun e => hb ((sup_le le_sup_left (sup_le le_sup_right
          ((conductor_le A).trans le_sup_left))) e)
    have he : cut A I ≤ cut A (conductor A) := Submodule.comap_mono hi
    exact ⟨Module.Finite.of_surjective (Submodule.factor he) (Submodule.factor_surjective he),
      (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective he)).trans hn⟩
  · exact fun h => ⟨_,hm.1,hm.2.1,h⟩

/-- The unobserved part of B/A is the orthogonal quotient of A
for the multiplication pairing of the readout. -/
theorem orthogonal_gap [FiniteDimensional k B] (A : Subalgebra k B) (f : B →ₗ[k] k)
    (hf : A.toSubmodule ≤ LinearMap.ker f) :
    let K := LinearMap.ker (rows A f).flip
    A.toSubmodule ≤ K ∧ finrank k (B ⧸ A.toSubmodule) =
      finrank k (A ⧸ cut A (LinearMap.ker (pairing f))) +
      finrank k (K ⧸ A.toSubmodule.submoduleOf K) := by
  intro K
  have h : A.toSubmodule ≤ K := by
    intro x hx
    rw [mem_flip_ker]
    exact fun a => LinearMap.mem_ker.mp (hf (A.mul_mem a.property hx))
  refine ⟨h,?_⟩
  have e : finrank k (B ⧸ K) = finrank k (A ⧸ cut A (LinearMap.ker (pairing f))) := by
    rw [← rank_eq_image,← (responses (action A) f).quotKerEquivRange.finrank_eq,ker_responses]
  have ha := A.toSubmodule.finrank_quotient_add_finrank
  have hk := K.finrank_quotient_add_finrank
  have hc := (A.toSubmodule.submoduleOf K).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at hc
  omega

end
end HTGeometry.ConstraintRelativity.RelativeDuality
