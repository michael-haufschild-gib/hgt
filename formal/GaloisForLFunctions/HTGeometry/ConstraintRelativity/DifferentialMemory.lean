import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RestrictionCotangent
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RelativeDuality

/-!
# Adjoining responses and detecting nonmembership

Inside the algebra C compatible with the restrictions, two operations
have a linear description in the same cotangent module. Adjoining a
family takes the span of its differentials. Detecting a discrepancy
requires a quotient of smallest dimension in which its differential
survives. When arbitrary elements of a larger product are allowed as
inputs, that second minimization is a different problem.
-/

namespace HTGeometry.ConstraintRelativity.Restrictions
open KaehlerDifferential Module Continuation RelativeDuality

noncomputable section
variable {R C ι : Type*} [CommRing R] [CommRing C] [Algebra R C]
  {L : ι → Ideal C} {A : Subalgebra R C}

theorem full_mono {U : Subalgebra R C} (ha : Full L A) (hu : A ≤ U) :
    Full L U := by
  intro i x
  obtain ⟨z,hz,h⟩ := ha i x
  exact ⟨z,hz,hu h⟩

theorem admissible_mono {K P : Submodule C Ω[C⁄R]} (hk : Admissible L K) (h : K ≤ P) :
    Admissible L P := by
  refine ⟨fun i x hx ω => h (hk.1 i x hx ω),?_⟩
  intro i ω
  obtain ⟨z,hz,he⟩ := hk.2 i ω
  exact ⟨z,hz,h he⟩

/-- The differential span of a generated algebra is computed on its
generators, without assuming any compatibility for the initial algebra. -/
theorem linearize_adjoin (L : ι → Ideal C) (A : Subalgebra R C) (S : Set C) :
    linearize L (Algebra.adjoin R ((A : Set C) ∪ S)) =
      linearize L A ⊔ Submodule.span C (D R C '' S) := by
  let U := Algebra.adjoin R ((A : Set C) ∪ S)
  let P := linearize L A ⊔ Submodule.span C (D R C '' S)
  have hp : Killed L P := fun i z hz ω =>
    Submodule.mem_sup_left (killed_linearize L A i z hz ω)
  have hu : A ≤ U := fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  apply le_antisymm
  · apply (linearize_le hp).mpr
    apply Algebra.adjoin_le
    rintro x (hx|hx)
    · exact mem_equations.mpr (Submodule.mem_sup_left (mem_equations.mp (le_linearize L A hx)))
    · exact mem_equations.mpr (Submodule.mem_sup_right (Submodule.subset_span ⟨x,hx,rfl⟩))
  · apply sup_le
    · exact (linearize_le (killed_linearize L U)).mpr (hu.trans (le_linearize L U))
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact mem_equations.mp (le_linearize L U (Algebra.subset_adjoin (Set.mem_union_right _ hx)))

/-- In the fibre of fixed restrictions the linear criterion is sufficient
for actual algebraic generation, at any order and over any base ring. -/
theorem mem_adjoin_iff (hd : DisjointChanges L) (ha : Full L A)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (S : Set C) (x : C) :
    x ∈ Algebra.adjoin R ((A : Set C) ∪ S) ↔
      D R C x ∈ linearize L A ⊔ Submodule.span C (D R C '' S) := by
  have h : A ≤ Algebra.adjoin R ((A : Set C) ∪ S) :=
    fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  rw [← linearize_adjoin,← mem_equations,equations_linearize hd (full_mono ha h) hij hik hjk]

/-- A subspace containing A and stable under multiplication by A is
already multiplicatively closed. Two different sites suffice here. -/
theorem product_mem (hd : DisjointChanges L) (ha : Full L A)
    {i j : ι} (hij : i ≠ j) (N : Submodule R C) (hn : A.toSubmodule ≤ N)
    (hs : ∀ a ∈ A, ∀ x ∈ N, a*x ∈ N) : ∀ x y : C, x ∈ N → y ∈ N → x*y ∈ N := by
  intro x y hx hy
  obtain ⟨u,hu,ea⟩ := ha i x
  obtain ⟨v,hv,eb⟩ := ha j y
  have hm : u ∈ N := by simpa only [sub_sub_cancel] using N.sub_mem hx (hn ea)
  have h := N.add_mem (hs _ ea _ hy) (hs _ eb _ hm)
  rw [sub_mul,sub_mul,mul_comm v,hd i j hij u hu v hv,sub_zero,mul_comm y,sub_add_cancel] at h
  exact h

section Field

variable {k : Type*} [Field k] [Algebra k C] {U : Subalgebra k C}

/-- In C every detector quotient can be obtained by enlarging the algebra
while still excluding the observed datum. -/
theorem retains_iff_intermediate (hd : DisjointChanges L) (ha : Full L U)
    {i j : ι} (hij : i ≠ j) (x : C) (n : ℕ) :
    retains (action U) U.toSubmodule x n ↔ ∃ F : Subalgebra k C, U ≤ F ∧ x ∉ F ∧
      FiniteDimensional k (C ⧸ F.toSubmodule) ∧ finrank k (C ⧸ F.toSubmodule) ≤ n := by
  constructor
  · rintro ⟨N,hn,hs,hx,hfin,hr⟩
    have hm := product_mem hd ha hij N hn (fun a ea => hs ⟨a,ea⟩)
    exact ⟨N.toSubalgebra (hn U.one_mem) hm,hn,hx,hfin,hr⟩
  · rintro ⟨F,hf,hx,hfin,hr⟩
    exact ⟨F.toSubmodule,hf,fun a _ eh => F.mul_mem (hf a.property) eh,hx,hfin,hr⟩

/-- The memory threshold is the smallest codimension of a C-submodule
containing the given constraints but missing the marked differential.
Admissibility of every enlargement follows automatically. -/
theorem retains_iff_differential (hd : DisjointChanges L) (ha : Full L U)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : C) (n : ℕ) :
    retains (action U) U.toSubmodule x n ↔
      ∃ P : Submodule C Ω[C⁄k], linearize L U ≤ P ∧ D k C x ∉ P ∧
        FiniteDimensional k (Ω[C⁄k] ⧸ P) ∧ finrank k (Ω[C⁄k] ⧸ P) ≤ n := by
  rw [retains_iff_intermediate hd ha hij]
  constructor
  · rintro ⟨F,hf,hx,hfin,hr⟩
    have hh := full_mono ha hf
    have he := equations_linearize hd hh hij hil hjl
    have e := (Submodule.quotEquivOfEq F.toSubmodule _ (congrArg Subalgebra.toSubmodule he.symm)).trans
      (discrepancyEquiv (admissible_linearize hh) i)
    refine ⟨linearize L F,?_,?_,e.finiteDimensional,e.finrank_eq.ge.trans hr⟩
    · exact (linearize_le (killed_linearize L F)).mpr (hf.trans (le_linearize L F))
    · rwa [← mem_equations,he]
  · rintro ⟨P,hp,hx,hfin,hr⟩
    have ht := admissible_mono (admissible_linearize ha) hp
    have e := discrepancyEquiv ht i
    exact ⟨equations P,(linearize_le ht.1).mp hp,hx,
      e.symm.finiteDimensional,e.finrank_eq.le.trans hr⟩

end Field

end
end HTGeometry.ConstraintRelativity.Restrictions
