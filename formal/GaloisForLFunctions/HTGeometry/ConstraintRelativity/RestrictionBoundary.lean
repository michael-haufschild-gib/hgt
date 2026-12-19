import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RestrictionCotangent
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Exact error of linearization

Allow overlapping restrictions, write J for the sum of their kernels,
and assume the subalgebra A surjects onto C/J. The elements satisfying
all its first differential equations along C/J are exactly A + J².
For two coordinate projections this can be all of C even when A is
the diagonal. This identifies the part lost by a first derivative.
-/

namespace HTGeometry.ConstraintRelativity.Restrictions
open KaehlerDifferential
noncomputable section

variable {R C ι : Type*} [CommRing R] [CommRing C] [Algebra R C]

/-- The inverse image of the image of A modulo I. -/
def enlarge (A : Subalgebra R C) (I : Ideal C) : Subalgebra R C where
  carrier := {x | ∃ z ∈ I, x - z ∈ A}
  zero_mem' := ⟨0,I.zero_mem,by simp⟩
  one_mem' := ⟨0,I.zero_mem,by simp⟩
  algebraMap_mem' r := ⟨0,I.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    exact ⟨u+v,I.add_mem hu hv,by rw [add_sub_add_comm]; exact A.add_mem hx hy⟩
  mul_mem' := by
    rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    refine ⟨(x-u)*v+y*u,I.add_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ hu),?_⟩
    rw [show x*y - ((x-u)*v+y*u) = (x-u)*(y-v) by ring]
    exact A.mul_mem hx hy

theorem le_enlarge (A : Subalgebra R C) (I : Ideal C) : A ≤ enlarge A I :=
  fun _ hx => ⟨0,I.zero_mem,by simpa only [sub_zero] using hx⟩

theorem mem_enlarge {A : Subalgebra R C} {I : Ideal C} {x} (hx : x ∈ I) :
    x ∈ enlarge A I := ⟨x,hx,by rw [sub_self]; exact A.zero_mem⟩

theorem enlarge_le {A U : Subalgebra R C} {I : Ideal C} :
    enlarge A I ≤ U ↔ A ≤ U ∧ ∀ x ∈ I, x ∈ U := by
  refine ⟨fun h => ⟨(le_enlarge A I).trans h,fun _ hx => h (mem_enlarge hx)⟩,?_⟩
  rintro ⟨ha,hi⟩ x ⟨z,hz,h⟩
  simpa only [sub_add_cancel] using U.add_mem (ha h) (hi _ hz)

theorem Killed.sum {L : ι → Ideal C} {K : Submodule C Ω[C⁄R]} (hk : Killed L K)
    (x : C) (hx : x ∈ iSup L) (ω : Ω[C⁄R]) : x • ω ∈ K := by
  refine Submodule.iSup_induction L (motive := fun u => u • ω ∈ K) hx
    (fun i z hz => hk i z hz _) (by simp) ?_
  intro a b ha hb
  rw [add_smul]
  exact K.add_mem ha hb

/-- Every first differential equation along C/J loses the products of
two changes, including ones from different overlapping views. -/
theorem square_satisfies {L : ι → Ideal C} {K : Submodule C Ω[C⁄R]}
    (hk : Killed L K) {x : C} (hx : x ∈ (iSup L)^2) : x ∈ equations K := by
  rw [sq] at hx
  apply Submodule.mul_induction_on (C := fun y => y ∈ equations K) hx
  · intro a ha b hb
    rw [mem_equations,Derivation.leibniz]
    exact K.add_mem (hk.sum a ha _) (hk.sum b hb _)
  · exact fun _ _ => (equations K).add_mem

private theorem kills_of_square {A : Subalgebra R C} {L : ι → Ideal C}
    (h : Covers A (iSup L)) (hs : ∀ x ∈ iSup L, ∀ y ∈ iSup L, x*y ∈ A) :
    equations (linearize L A) ≤ A := by
  obtain ⟨δ,hker,hrep⟩ := correction_derivation A _ h hs
  let P := overlap A _ h hs
  let f := δ.liftKaehlerDifferential
  have hf (x) : f (D R C x) = δ x := δ.liftKaehlerDifferential_comp_D x
  have kills : Killed L (LinearMap.ker f) := by
    intro i w hw ω
    have h' := Ideal.mem_iSup_of_mem (S := L) i hw
    let g := w • f
    have ht : (⊤ : Submodule C Ω[C⁄R]) ≤ LinearMap.ker g := by
      rw [← span_range_derivation]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨z,hz,he⟩ := h x
      change D R C x ∈ LinearMap.ker g
      rw [LinearMap.mem_ker]
      change w • f (D R C x) = 0
      rw [hf,hrep x z hz he,Algebra.smul_def]
      change Ideal.Quotient.mk P w * Ideal.Quotient.mk P z = 0
      rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨(iSup L).mul_mem_left _ hz,hs _ h' _ hz⟩
    rw [LinearMap.mem_ker,map_smul]
    exact LinearMap.mem_ker.mp (ht (Submodule.mem_top (x := ω)))
  have le : linearize L A ≤ LinearMap.ker f := by
    apply (linearize_le kills).mpr
    intro x hx
    rw [mem_equations,LinearMap.mem_ker,hf,hker]
    exact hx
  intro x hx
  exact (hker x).mp ((hf x).symm.trans (LinearMap.mem_ker.mp (le (mem_equations.mp hx))))

/-- The error of the cotangent reconstruction is precisely the square
of the aggregate ideal, modulo the original algebra. -/
theorem closure_eq {A : Subalgebra R C} {L : ι → Ideal C}
    (h : Covers A (iSup L)) :
    equations (linearize L A) = enlarge A ((iSup L)^2) := by
  let U := enlarge A ((iSup L)^2)
  have ha : A ≤ U := le_enlarge _ _
  have hu : Covers U (iSup L) := by
    intro x
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨z,hz,ha he⟩
  have hs : ∀ x ∈ iSup L, ∀ y ∈ iSup L, x*y ∈ U := by
    intro x hx y hy
    exact mem_enlarge (by rw [sq]; exact Ideal.mul_mem_mul hx hy)
  have hl := (linearize_le (A := A) (killed_linearize L U)).mpr (ha.trans (le_linearize L U))
  apply le_antisymm
  · intro x hx
    exact kills_of_square hu hs (mem_equations.mpr (hl (mem_equations.mp hx)))
  · exact enlarge_le.mpr ⟨le_linearize L A,fun _ hx => square_satisfies (killed_linearize L A) hx⟩

theorem exact_iff_square {A : Subalgebra R C} {L : ι → Ideal C}
    (h : Covers A (iSup L)) :
    equations (linearize L A) = A ↔ ∀ x ∈ (iSup L)^2, x ∈ A := by
  rw [closure_eq h]
  exact ⟨fun he => (enlarge_le.mp he.le).2,
    fun hs => le_antisymm (enlarge_le.mpr ⟨le_rfl,hs⟩) (le_enlarge _ _)⟩

/-- Restriction to either of two scalar sites. -/
def omitted (R : Type*) [CommRing R] (i : Bool) : Ideal (Bool → R) where
  carrier := {x | x (!i) = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x (!i) + y (!i) = 0
    rw [hx,hy,zero_add]
  smul_mem' := by
    intro x y hy
    change x (!i) * y (!i) = 0
    rw [hy,mul_zero]

/-- Two projections suffice for failure over every nonzero commutative
ring. The diagonal already gives both proper images. -/
theorem two_sites (R : Type*) [CommRing R] [Nontrivial R] :
    let A : Subalgebra R (Bool → R) := ⊥
    DisjointChanges (omitted R) ∧ Full (omitted R) A ∧
    equations (linearize (omitted R) A) = ⊤ ∧ A ≠ ⊤ := by
  intro A
  have h (x : Bool → R) : x ∈ iSup (omitted R) := by
    let u (i : Bool) := if i then x i else 0
    have hu : u ∈ omitted R true := rfl
    have hv : x-u ∈ omitted R false := sub_self _
    simpa only [sub_add_cancel] using (iSup (omitted R)).add_mem
      (Ideal.mem_iSup_of_mem false hv) (Ideal.mem_iSup_of_mem true hu)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij x hx y hy
    change x (!i) = 0 at hx
    change y (!j) = 0 at hy
    funext k
    cases i <;> cases j <;> cases k <;> simp_all
  · intro i x
    let y := algebraMap R (Bool → R) (x (!i))
    refine ⟨x-y,show x (!i) - x (!i) = 0 from sub_self _,?_⟩
    rw [sub_sub_cancel]
    exact A.algebraMap_mem _
  · apply top_unique
    intro x _
    apply square_satisfies (killed_linearize (omitted R) A)
    rw [sq]
    simpa only [mul_one] using Ideal.mul_mem_mul (h x) (h 1)
  · intro e
    let v : Bool → R := fun i => if i then 1 else 0
    have he : v ∈ A := by rw [e]; trivial
    obtain ⟨r,hr⟩ := Algebra.mem_bot.mp he
    exact zero_ne_one ((show r = 0 from congrFun hr false).symm.trans
      (show r = 1 from congrFun hr true))

end
end HTGeometry.ConstraintRelativity.Restrictions
