import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Subalgebras with prescribed restrictions

Let C be a commutative R-algebra. Restriction i forgets an ideal Lᵢ.
We seek all subalgebras A giving the same image as C on every restriction.
For three or more pairwise annihilating ideals, each such A determines
an entire quotient of the module of Kähler differentials. More precisely,
put J = ∑ Lᵢ and W = Ω(C/R) / J Ω(C/R). The admissible subalgebras correspond
in both directions to the submodules K of W with K + d(Lᵢ) = W for every i.
The subalgebra is the inverse image of K under the universal derivative.

The proof first recovers a derivation from a single ideal I for which
A + I = C and I² ⊆ A. Two additional disjoint corrections force I² ⊆ A.
No finite generation, field hypothesis or reducedness is required.
-/

namespace HTGeometry.ConstraintRelativity.Restrictions

open KaehlerDifferential
noncomputable section

variable {R C ι : Type*} [CommRing R] [CommRing C] [Algebra R C]

/-- The subalgebra maps onto the quotient by I. -/
def Covers (A : Subalgebra R C) (I : Ideal C) : Prop :=
  ∀ x : C, ∃ z ∈ I, x - z ∈ A

/-- The intersection of A with I is an ideal of C whenever A + I = C
and I² lies in A. -/
def overlap (A : Subalgebra R C) (I : Ideal C) (h : Covers A I)
    (hs : ∀ x ∈ I, ∀ y ∈ I, x*y ∈ A) : Ideal C where
  carrier := {x | x ∈ I ∧ x ∈ A}
  zero_mem' := ⟨I.zero_mem,A.zero_mem⟩
  add_mem' := fun {x y} hx hy => ⟨I.add_mem hx.1 hy.1,A.add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro c x hx
    obtain ⟨u,hu,ha⟩ := h c
    refine ⟨I.mul_mem_left c hx.1,?_⟩
    change c*x ∈ A
    simpa only [sub_mul,sub_add_cancel] using A.add_mem (A.mul_mem ha hx.2) (hs _ hu _ hx.1)

/-- An R-linear representative of the discrepancy, valued in C/(A ∩ I).
Any choice of a correction in I gives the same class. -/
theorem correction_derivation (A : Subalgebra R C) (I : Ideal C) (h : Covers A I)
    (hs : ∀ x ∈ I, ∀ y ∈ I, x*y ∈ A) :
    ∃ δ : Derivation R C (C ⧸ overlap A I h hs),
      (∀ x, δ x = 0 ↔ x ∈ A) ∧
      ∀ x z, z ∈ I → x - z ∈ A → δ x = Ideal.Quotient.mk _ z := by
  let P := overlap A I h hs
  have fixes : ∀ x : C, ∃ z ∈ I, x - z ∈ A := h
  choose z hz ha using fixes
  let q : C →ₐ[R] C ⧸ P := Ideal.Quotient.mkₐ R P
  let f (x : C) := q (z x)
  have well (x u : C) (hu : u ∈ I) (hx : x - u ∈ A) : f x = q u := by
    apply Ideal.Quotient.eq.mpr
    refine ⟨I.sub_mem (hz x) hu,?_⟩
    have e : z x - u = (x - u) - (x - z x) := by ring
    rw [e]
    exact A.sub_mem hx (ha x)
  have vanish (x) : f x = 0 ↔ x ∈ A := by
    constructor
    · intro hx
      have hp : z x ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
      simpa only [sub_add_cancel] using A.add_mem (ha x) hp.2
    · intro hx
      exact (well x 0 I.zero_mem (by simpa only [sub_zero] using hx)).trans (map_zero q)
  let F : C →ₗ[R] C ⧸ P :=
    { toFun := f
      map_add' := by
        intro x y
        have e : x+y-(z x+z y) = x-z x + (y-z y) := by ring
        rw [well _ _ (I.add_mem (hz x) (hz y)) (e ▸ A.add_mem (ha x) (ha y)),map_add]
      map_smul' := by
        intro c x
        have hz' : c • z x ∈ I := by
          rw [Algebra.smul_def]
          exact I.mul_mem_left _ (hz x)
        rw [well _ _ hz' (by rw [← smul_sub]; exact A.smul_mem (ha x) c),map_smul]
        rfl }
  have leib (x y) : F (x*y) = x • F y + y • F x := by
    have hu := I.add_mem (I.mul_mem_left x (hz y)) (I.mul_mem_left y (hz x))
    have he : x*y - (x*z y+y*z x) = (x-z x)*(y-z y)-z x*z y := by ring
    have hm : x*y - (x*z y+y*z x) ∈ A := by
      rw [he]
      exact A.sub_mem (A.mul_mem (ha x) (ha y)) (hs _ (hz x) _ (hz y))
    change f (x*y) = x • q (z y) + y • q (z x)
    rw [well _ _ hu hm,map_add,map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    rfl
  exact ⟨⟨F,(vanish 1).mpr A.one_mem,leib⟩,vanish,well⟩

/-- Each coordinate change lies in an ideal. Distinct changes multiply to zero. -/
def DisjointChanges (L : ι → Ideal C) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, x*y = 0

/-- Joint agreement of the images of A and C under all restrictions. -/
def Full (L : ι → Ideal C) (A : Subalgebra R C) : Prop := ∀ i, Covers A (L i)

variable {L : ι → Ideal C} {A : Subalgebra R C}

/-- With two other independent corrections, every product of changes
at one site belongs to A. -/
theorem square_mem (hd : DisjointChanges L) (ha : Full L A)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ x ∈ L i, ∀ y ∈ L i, x*y ∈ A := by
  intro x hx y hy
  obtain ⟨u,hu,hu'⟩ := ha j x
  obtain ⟨v,hv,hv'⟩ := ha k y
  have he := A.mul_mem hu' hv'
  rw [sub_mul,mul_sub,mul_sub,hd i k hik x hx v hv,hd j i hij.symm u hu y hy,
    hd j k hjk u hu v hv,sub_zero,sub_zero,sub_zero] at he
  exact he

/-- Quotients of Ω(C/R) on which every Lᵢ acts by zero, presented by
their kernels to avoid choosing coordinates on the quotient. -/
def Killed (L : ι → Ideal C) (K : Submodule C Ω[C⁄R]) : Prop :=
  ∀ i, ∀ z ∈ L i, ∀ ω : Ω[C⁄R], z • ω ∈ K

/-- Every quotient class can be supplied by a single change at any site. -/
def Admissible (L : ι → Ideal C) (K : Submodule C Ω[C⁄R]) : Prop :=
  Killed L K ∧ ∀ i (ω : Ω[C⁄R]), ∃ z ∈ L i, ω - D R C z ∈ K

/-- The inverse image under d is multiplicatively closed by Leibniz. -/
def equations (K : Submodule C Ω[C⁄R]) : Subalgebra R C where
  carrier := {x | D R C x ∈ K}
  add_mem' := by
    intro x y hx hy
    change D R C (x+y) ∈ K
    rw [map_add]
    exact K.add_mem hx hy
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change D R C (x*y) ∈ K
    rw [Derivation.leibniz]
    exact K.add_mem (K.smul_mem x hy) (K.smul_mem y hx)
  algebraMap_mem' := by
    intro r
    change D R C (algebraMap R C r) ∈ K
    rw [Derivation.map_algebraMap]
    exact K.zero_mem

theorem mem_equations {K : Submodule C Ω[C⁄R]} {x : C} :
    x ∈ equations K ↔ D R C x ∈ K := Iff.rfl

theorem full_equations {K : Submodule C Ω[C⁄R]} (hk : Admissible L K) :
    Full L (equations K) := by
  intro i x
  obtain ⟨z,hz,he⟩ := hk.2 i (D R C x)
  exact ⟨z,hz,mem_equations.mpr (by rw [map_sub]; exact he)⟩

/-- In the module of differentials modulo ∑ Lᵢ Ω, take the submodule
generated by differentials of elements of A. -/
def linearize (L : ι → Ideal C) (A : Subalgebra R C) : Submodule C Ω[C⁄R] :=
  Submodule.span C ((D R C '' (A : Set C)) ∪
    {w | ∃ i, ∃ z ∈ L i, ∃ ω : Ω[C⁄R], w = z • ω})

theorem le_linearize (L : ι → Ideal C) (A : Subalgebra R C) :
    A ≤ equations (linearize L A) :=
  fun x hx => mem_equations.mpr (Submodule.subset_span (.inl ⟨x,hx,rfl⟩))

theorem killed_linearize (L : ι → Ideal C) (A : Subalgebra R C) :
    Killed L (linearize L A) :=
  fun i z hz ω => Submodule.subset_span (.inr ⟨i,z,hz,ω,rfl⟩)

/-- The conditions on K are linear, including the ability to supply
every class from any one site. -/
theorem admissible_linearize (ha : Full L A) : Admissible L (linearize L A) := by
  refine ⟨killed_linearize L A,?_⟩
  intro i ω
  have hw : ω ∈ Submodule.span C (Set.range (D R C)) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨z,hz,h⟩ := ha i x
    exact ⟨z,hz,by rw [← map_sub]; exact mem_equations.mp (le_linearize L A h)⟩
  | zero => exact ⟨0,(L i).zero_mem,by simp⟩
  | add w v _ _ hw hv =>
    obtain ⟨x,hx,ex⟩ := hw
    obtain ⟨y,hy,ey⟩ := hv
    refine ⟨x+y,(L i).add_mem hx hy,?_⟩
    rw [map_add,add_sub_add_comm]
    exact (linearize L A).add_mem ex ey
  | smul c w _ hw =>
    obtain ⟨x,hx,he⟩ := hw
    refine ⟨c*x,(L i).mul_mem_left c hx,?_⟩
    rw [Derivation.leibniz,← sub_sub,← smul_sub]
    exact (linearize L A).sub_mem ((linearize L A).smul_mem _ he)
      (killed_linearize L A i x hx _)

theorem linearize_le {K : Submodule C Ω[C⁄R]} (hk : Killed L K) :
    linearize L A ≤ K ↔ A ≤ equations K := by
  constructor
  · intro h x hx
    exact mem_equations.mpr (h (mem_equations.mp (le_linearize L A hx)))
  · intro h
    apply Submodule.span_le.mpr
    rintro _ (⟨x,hx,rfl⟩ | ⟨i,z,hz,ω,rfl⟩)
    · exact mem_equations.mp (h hx)
    · exact hk i z hz ω

/-- Once all restrictions are present, the submodule of the cotangent
module is uniquely recovered from its algebra of solutions. -/
theorem linearize_equations [Nonempty ι] {K : Submodule C Ω[C⁄R]}
    (hk : Admissible L K) : linearize L (equations K) = K := by
  have h := (linearize_le (A := equations K) hk.1).mpr le_rfl
  apply le_antisymm h
  intro ω hw
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z,_,hz⟩ := (admissible_linearize (full_equations hk)).2 i ω
  have e : D R C z ∈ K := by simpa only [sub_sub_cancel] using K.sub_mem hw (h hz)
  have hg := mem_equations.mp (le_linearize L (equations K) (mem_equations.mpr e))
  simpa only [sub_add_cancel] using (linearize L (equations K)).add_mem hz hg

/-- Differential membership is exact as soon as one site permits two
other disjoint corrections. -/
theorem equations_linearize (hd : DisjointChanges L) (ha : Full L A)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    equations (linearize L A) = A := by
  have hs := square_mem hd ha hij hik hjk
  obtain ⟨δ,hker,hrep⟩ := correction_derivation A (L i) (ha i) hs
  let P := overlap A (L i) (ha i) hs
  let f := δ.liftKaehlerDifferential
  have hf (x) : f (D R C x) = δ x := δ.liftKaehlerDifferential_comp_D x
  have kills : Killed L (LinearMap.ker f) := by
    intro m w hw ω
    have hw' : ω ∈ Submodule.span C (Set.range (D R C)) := by
      rw [span_range_derivation]; trivial
    induction hw' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x,rfl⟩ := hv
      obtain ⟨z,hz,he⟩ := ha i x
      rw [LinearMap.mem_ker,map_smul,hf,hrep x z hz he,Algebra.smul_def]
      change Ideal.Quotient.mk P w * Ideal.Quotient.mk P z = 0
      rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨(L i).mul_mem_left w hz,?_⟩
      by_cases me : m = i
      · subst m; exact hs _ hw _ hz
      · rw [hd m i me w hw z hz]; exact A.zero_mem
    | zero => simp
    | add a b _ _ hg hh =>
      rw [smul_add]
      exact (LinearMap.ker f).add_mem hg hh
    | smul c u _ hu =>
      rw [smul_comm]
      exact (LinearMap.ker f).smul_mem c hu
  have le : linearize L A ≤ LinearMap.ker f := by
    apply (linearize_le kills).mpr
    intro x hx
    rw [mem_equations,LinearMap.mem_ker,hf,hker]
    exact hx
  refine le_antisymm (fun x hx => ?_) (le_linearize L A)
  exact (hker x).mp ((hf x).symm.trans (LinearMap.mem_ker.mp (le (mem_equations.mp hx))))

/-- All subalgebras inducing the given images, ordered by inclusion,
classified by an arrangement in the module of Kähler differentials. -/
def classification (R : Type*) [CommRing R] [Algebra R C]
    (hd : DisjointChanges L) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {K : Submodule C Ω[C⁄R] // Admissible L K} ≃o {A : Subalgebra R C // Full L A} where
  toFun K := ⟨equations K.val,full_equations K.property⟩
  invFun A := ⟨linearize L A.val,admissible_linearize A.property⟩
  left_inv K := by
    haveI : Nonempty ι := ⟨i⟩
    exact Subtype.ext (linearize_equations K.property)
  right_inv A := Subtype.ext (equations_linearize hd A.property hij hik hjk)
  map_rel_iff' := by
    intro K P
    change equations K.val ≤ equations P.val ↔ K.val ≤ P.val
    rw [← linearize_le P.property.1]
    haveI : Nonempty ι := ⟨i⟩
    rw [linearize_equations K.property]

/-- The differential of a datum in the chosen quotient. -/
def differential (K : Submodule C Ω[C⁄R]) : C →ₗ[R] (Ω[C⁄R] ⧸ K) :=
  (K.mkQ.restrictScalars R).comp (D R C).toLinearMap

theorem differential_apply (K : Submodule C Ω[C⁄R]) (x) :
    differential K x = K.mkQ (D R C x) := rfl

theorem ker_differential (K : Submodule C Ω[C⁄R]) :
    LinearMap.ker (differential K) = (equations K).toSubmodule := by
  apply SetLike.ext
  intro x
  rw [LinearMap.mem_ker,differential_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

/-- The differential evaluates each marked element. Every quotient class
is the value of a single change on any specified site. -/
theorem realize_at {K : Submodule C Ω[C⁄R]} (hk : Admissible L K)
    (i : ι) (v : Ω[C⁄R] ⧸ K) : ∃ z ∈ L i, differential K z = v := by
  obtain ⟨ω,rfl⟩ := K.mkQ_surjective v
  obtain ⟨z,hz,he⟩ := hk.2 i ω
  refine ⟨z,hz,?_⟩
  rw [differential_apply,eq_comm,← sub_eq_zero,← map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact he

/-- The additive discrepancy space is the entire cotangent quotient. -/
def discrepancyEquiv {K : Submodule C Ω[C⁄R]} (hk : Admissible L K) (i : ι) :
    (C ⧸ (equations K).toSubmodule) ≃ₗ[R] (Ω[C⁄R] ⧸ K) :=
  (Submodule.quotEquivOfEq _ _ (ker_differential K).symm).trans
    ((differential K).quotKerEquivOfSurjective (fun v => by
      obtain ⟨z,_,he⟩ := realize_at hk i v
      exact ⟨z,he⟩))

theorem discrepancyEquiv_apply {K : Submodule C Ω[C⁄R]} (hk : Admissible L K)
    (i : ι) (x : C) : discrepancyEquiv hk i (Submodule.Quotient.mk x) = differential K x := by
  rw [discrepancyEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Every multiplication by an attainable datum becomes scalar action
on the cotangent quotient. -/
theorem differential_mul {K : Submodule C Ω[C⁄R]} {a : C} (ha : a ∈ equations K) (x : C) :
    differential K (a*x) = a • differential K x := by
  have he := LinearMap.mem_ker.mp (show a ∈ LinearMap.ker (differential K) by
    rw [ker_differential]; exact ha)
  rw [differential_apply] at he
  rw [differential_apply,Derivation.leibniz,map_add,map_smul,map_smul,he,smul_zero,
    add_zero,differential_apply]

/-- On the discrepancy module, multiplication by any element of C
already acts as multiplication by some element of the subalgebra. -/
theorem action_descends {K : Submodule C Ω[C⁄R]} (hk : Admissible L K)
    (i : ι) (x : C) : ∃ a ∈ equations K, ∀ v : Ω[C⁄R] ⧸ K, x • v = a • v := by
  obtain ⟨z,hz,ha⟩ := full_equations hk i x
  refine ⟨x-z,ha,fun v => ?_⟩
  obtain ⟨ω,rfl⟩ := K.mkQ_surjective v
  have e : K.mkQ (z • ω) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hk.1 i _ hz _
  rw [sub_smul,← map_smul K.mkQ z,e,sub_zero]

end
end HTGeometry.ConstraintRelativity.Restrictions
