import GaloisForLFunctions.HTGeometry.Distinctions.ObservedSeparators

/-!
# Exact positive gluing for families of observations

Two kinds of reports suffice to test universal joint realization on
a cube. Singleton peaks detect missing full views and complementary
rows detect inconsistent choices of labels. Jointly they force the
observed separators needed for constructive gluing.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

theorem Decomposable.repair (h : Decomposable H) (p : LocallyPositive H w)
    (s : S ⊆ ⋃₀ H) : ∃ u, Positive u ∧ ∀ D ∈ observed H, D ⊆ S → Agree u w D := by
  suffices aux : ∀ n : ℕ, ∀ T ⊆ ⋃₀ H, T.ncard < n →
      ∃ u, Positive u ∧ ∀ D ∈ observed H, D ⊆ T → Agree u w D from
    aux _ S s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ m => (Nat.not_lt_zero _ m).elim
  | succ n ih =>
    intro T t k
    rcases h T t with ⟨A,a,b⟩|⟨A,l,B,m,_,g,f⟩
    · obtain ⟨u,d,e⟩ := p A a
      exact ⟨u,d,fun _ _ q => e.mono (q.trans b)⟩
    have smaller (D : Set I) (d : D ⊂ T) : D.ncard < n :=
      lt_of_lt_of_le (Set.ncard_lt_ncard d) (Nat.le_of_lt_succ k)
    obtain ⟨u,r,x⟩ := ih A (l.1.trans t) (smaller _ l)
    obtain ⟨v,o,y⟩ := ih B (m.1.trans t) (smaller _ m)
    have j := (x _ g Set.inter_subset_left).trans (y _ g Set.inter_subset_right).symm
    obtain ⟨z,_,q,a,b⟩ := (full_recombine A B).couple (all_supported _) (all_supported _) r o j
    refine ⟨z,q,fun D d e => ?_⟩
    obtain ⟨E,k',i⟩ := d
    have d' : D ∈ observed H := ⟨E,k',i⟩
    have o' : D ⊆ E ∩ T := fun _ h' => ⟨i h',e h'⟩
    rcases f E k' with p'|p'
    · exact (a.mono (o'.trans p')).trans (x _ d' (o'.trans p'))
    exact (b.mono (o'.trans p')).trans (y _ d' (o'.trans p'))

theorem Decomposable.glue (h : Decomposable H) : PositiveGlue Set.univ H R := by
  apply repair_iff.mpr
  intro w p
  obtain ⟨u,t,g⟩ := h.repair p Set.Subset.rfl
  exact ⟨u,t,fun A a => g _ ⟨A,a,Set.Subset.rfl⟩ (Set.subset_sUnion_of_mem a)⟩

theorem full_gluing [Nontrivial R] (h : H.Nonempty) :
    PositiveGlue Set.univ H R ↔ Decomposable H :=
  ⟨fun g => separators (g.conformal h) g.orientable,Decomposable.glue⟩

theorem two_obstructions [Nontrivial R] (h : H.Nonempty) :
    PositiveGlue Set.univ H R ↔ Conformal H ∧ Orientable H :=
  ⟨fun g => ⟨g.conformal h,g.orientable⟩,fun t => (separators t.1 t.2).glue⟩

theorem positive_regions [Nontrivial R] (s : H ⊆ shattered C) (h : H.Nonempty) :
    PositiveGlue C H R ↔ ⋃₀ H ∈ shattered C ∧ Decomposable H := by
  rw [full_regions s h,full_gluing h]

theorem by_extension [Nontrivial R] (h : H.Nonempty) (d : Decomposable H) :
    PositiveGlue C H R ↔ ExtendsRecords C H :=
  ⟨fun g => g.extends_records h,fun e => d.glue.restrict e⟩

#print axioms Decomposable.repair
#print axioms Decomposable.glue
#print axioms full_gluing
#print axioms two_obstructions
#print axioms positive_regions
#print axioms by_extension

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
