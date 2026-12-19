import GaloisForLFunctions.HTGeometry.Distinctions.Irreducible

/-!
# Two ways of finding the primitive experiments

One can minimize all visible change families before studying their
least changes, or minimize among the families of least changes.
One can also simply ask for reversible ambiguity. All three
procedures pick out the same experiments and their entire response.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

variable {r : Setoid I}

def FirstFamily (C M : Set (Set I)) :=
  M ∈ smallCatalog C ∧ M.Nonempty ∧ ∀ Q ∈ smallCatalog C, Q.Nonempty → Q ⊆ M → Q = M

theorem family_iff (h : Completes C) (a : C.Nonempty) :
    FirstFamily C (edges r) ↔ IsCoatom r := by
  constructor
  · rintro ⟨_,n,w⟩
    refine ⟨edges_nonempty.mp n,fun s i => by_contra fun q => i.ne ?_⟩
    have v : edges s ∈ smallCatalog C := ⟨_,of_legal h a (span_legal _),least_largest s⟩
    exact edges_injective (w _ v (edges_nonempty.mpr q) (edges_le.mpr i.le)).symm
  intro k
  refine ⟨⟨_,of_legal h a (span_legal _),least_largest r⟩,edges_nonempty.mpr k.1,?_⟩
  intro Q q u t
  obtain ⟨s,rfl,_⟩ := (full_order h a).mp q
  exact congrArg edges (proper_above (coatom_iff.mp k).2 (edges_le.mp t)
    (edges_nonempty.mp u))

theorem minimal_iff (h : Completes C) (a : C.Nonempty) (k : legal K) :
    Irreducible C (evenFinite I \ K) ↔ IsCoatom (partition K) := by
  rw [irreducible_iff h a]
  constructor
  · rintro ⟨S,d,v⟩
    have e := le_antisymm ((unique_kernel (orth_legal S).2 k.2).mp v.ge)
      ((unique_kernel k.2 (orth_legal S).2).mp v.le)
    rw [e,orth_partition]
    exact (coatom_ker _).mpr d
  intro v
  obtain ⟨S,t⟩ := narrow_iff.mp (coatom_iff.mp v).2
  refine ⟨S,(coatom_ker _).mp (show IsCoatom (questionOf S) by rw [t]; exact v),?_⟩
  have e := (resolves k (coatom_iff.mp v).2).trans
    ((congrArg span t.symm).trans (span_eq_orth S))
  rw [e]; rfl

theorem ordered_iff (h : Completes C) (a : C.Nonempty) (p : M ∈ Catalog C) :
    Irreducible C M ↔ FirstFamily C (least M) := by
  obtain ⟨K,k,t,rfl⟩ := (classification h a).mp p
  rw [minimal_iff h a ⟨k,t⟩,least_eq k,family_iff h a]

theorem exchange_iff (h : Completes C) (a : C.Nonempty) (p : M ∈ Catalog C) :
    Irreducible C M ↔ M.Nonempty ∧ Rigid (least M) := by
  rw [← least_visible h a p]
  obtain ⟨K,k,t,rfl⟩ := (classification h a).mp p
  rw [minimal_iff h a ⟨k,t⟩,least_eq k,recover_exchange]

theorem reversals_iff (h : Completes C) (a : C.Nonempty) (p : M ∈ Catalog C) :
    Irreducible C M ↔ M.Nonempty ∧ Reversals (least M) := by
  rw [← least_visible h a p]
  obtain ⟨K,k,t,rfl⟩ := (classification h a).mp p
  rw [minimal_iff h a ⟨k,t⟩,least_eq k,recover_reversals]

theorem reconstruct (h : Completes C) (a : C.Nonempty)
    (v : Irreducible C M) (p : P ∈ Catalog C) (e : least M = least P) : M = P := by
  have t := (ordered_iff h a v.1).mp v
  obtain ⟨K,k,b,rfl⟩ := (classification h a).mp v.1
  obtain ⟨L,l,d,rfl⟩ := (classification h a).mp p
  rw [least_eq k] at t e
  rw [least_eq l] at e
  have g := (coatom_iff.mp ((family_iff h a).mp t)).2
  have f := edges_injective e
  have u := (resolves ⟨k,b⟩ g).trans ((congrArg span f).trans
    (resolves ⟨l,d⟩ (f ▸ g)).symm)
  rw [u]

theorem generated (h : Completes C) (a : C.Nonempty) (p : M ∈ Catalog C) :
    D ∈ M ↔ ∃ P, Irreducible C P ∧ P ⊆ M ∧ D ∈ P := by
  refine ⟨fun d => ?_,fun ⟨_,_,l,i⟩ => l i⟩
  obtain ⟨K,k,t,rfl⟩ := (classification h a).mp p
  obtain ⟨S,g,m⟩ := (decomposition ⟨k,t⟩).mp d
  exact ⟨singleTest S,first_minimal h a (singleTest_first.mp ⟨D,m⟩),
    fun _ i => (decomposition ⟨k,t⟩).mpr ⟨S,g,i⟩,m⟩

theorem no_missing_atom (h : Completes C) (a : C.Nonempty) :
    Irreducible C M ↔
      M ∈ Catalog C ∧ ∃ f : I → Prop, First f ∧ least M = supports f := by
  constructor
  · intro v
    obtain ⟨S,k,rfl⟩ := (irreducible_iff h a).mp v
    exact ⟨v.1,_,k,least_singleTest _⟩
  rintro ⟨p,f,k,e⟩
  apply (exchange_iff h a p).mpr
  rw [← least_visible h a p,e]
  exact ⟨support_nonempty.mpr k.1,geometry_of_first k⟩

#print axioms family_iff
#print axioms minimal_iff
#print axioms ordered_iff
#print axioms exchange_iff
#print axioms reversals_iff
#print axioms reconstruct
#print axioms generated
#print axioms no_missing_atom

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
