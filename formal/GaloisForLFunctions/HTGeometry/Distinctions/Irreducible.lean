import GaloisForLFunctions.HTGeometry.Distinctions.ExperimentOrder

/-!
# Irreducible experiments and the recovery of reversible exchange

No pair relation, compatibility, switch, or rule on diagnostics
is given. Order all visible change families by inclusion and retain
the least nonempty ones. Exactly these and all of these have a
reversible ambiguity geometry on their minimal changes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

def Irreducible (C M : Set (Set I)) :=
  M ∈ Catalog C ∧ M.Nonempty ∧ ∀ Q ∈ Catalog C, Q.Nonempty → Q ⊆ M → Q = M

def Rigid (M : Set (Set I)) :=
  Geometry (pool M) (alternatives (pool M))

def Reversals (M : Set (Set I)) :=
  ∀ s, Critical (pool M) s → Reversible (inverseMin (pool M) s)

variable {r : Setoid I}

theorem quotient_first : First (Quotient.mk r) ↔ IsCoatom r := by
  have t : Setoid.ker (Quotient.mk r) = r := Setoid.ext fun _ _ => Quotient.eq
  rw [← coatom_ker,t]

theorem recover_exchange :
    (edges r).Nonempty ∧ Rigid (edges r) ↔ IsCoatom r := by
  rw [← quotient_first]
  refine ⟨fun ⟨a,t⟩ => first_iff_exchange.mpr ⟨support_nonempty.mp a,?_⟩,
    fun h => ⟨support_nonempty.mpr h.1,geometry_of_first h⟩⟩
  rw [← compatibility]
  exact t.2.2.choose

theorem recover_reversals :
    (edges r).Nonempty ∧ Reversals (edges r) ↔ IsCoatom r := by
  rw [← quotient_first,first_iff_reversible]
  refine and_congr support_nonempty ⟨fun t s k => ?_,fun t s k => ?_⟩
  · exact t s (critical_iff.mpr k)
  exact t s (critical_iff.mp k)

theorem resolves (k : legal K) (v : Narrow (partition K)) :
    K = span (partition K) := by
  refine Set.Subset.antisymm ?_ ((adjunction k).mpr le_rfl)
  intro D d
  refine ⟨k.2 d,fun S t => ?_⟩
  by_cases g : questionOf S = ⊤
  · have u : D ∈ orth S := internal (orth_legal S).1 (k.2 d) (by
      rw [orth_partition,g]; exact fun _ _ _ _ => trivial)
    exact u.2
  have e := proper_above v t g
  obtain ⟨i,j,n⟩ := visible.mp g
  have b : toggle {i} {j} ∉ K :=
    fun w => n (e.ge ((partition_iff k.1 _ _).mpr w))
  have p : toggle {i} {j} ∈ evenFinite I := ((orth_pair Set.univ i j).mpr rfl).1
  obtain ⟨T,u,w⟩ := finite_separation k.1 k.finite p.1 b
  have c : questionOf T ≠ ⊤ :=
    fun m => w ((orth_pair T i j).mpr (silent_iff_top.mp m i j)).2
  have l := proper_above v (partition_le_cut k u) c
  have f : orth S = orth T := by rw [← span_eq_orth,← span_eq_orth,e,l]
  exact (show D ∈ orth S from f.symm ▸ (show D ∈ orth T from ⟨k.2 d,u _ d⟩)).2

theorem singleTest_first : (singleTest S).Nonempty ↔ First (question S) := by
  have w : (least (singleTest S)).Nonempty ↔ (singleTest S).Nonempty := by
    refine ⟨fun ⟨_,k⟩ => ⟨_,k.1⟩,?_⟩
    rintro ⟨_,d⟩
    obtain ⟨D,v,_⟩ := crosses (orth_legal S).1 d
    rw [singleTest,least_eq (orth_legal S).1]
    exact ⟨D,v⟩
  rw [← w,least_singleTest]
  refine ⟨fun g => ?_,fun g => support_nonempty.mpr g.1⟩
  exact ((narrow_ker _).mp (narrow_question S)).resolve_left (support_nonempty.mp g)

theorem first_minimal (h : Completes C) (a : C.Nonempty) (v : First (question S)) :
    Irreducible C (singleTest S) := by
  refine ⟨of_legal h a (orth_legal S),singleTest_first.mpr v,?_⟩
  intro Q q u l
  obtain ⟨K,k,g,rfl⟩ := (classification h a).mp q
  have t := partition_mono (orth_legal S).1 k ((unique_kernel g (orth_legal S).2).mp l)
  rw [orth_partition] at t
  have p := (least_visible h a q).mpr u
  rw [least_eq k,edges_nonempty] at p
  have e := proper_above (narrow_question S) t p
  have j : Narrow (partition K) := by rw [e]; exact narrow_question S
  rw [resolves ⟨k,g⟩ j,e,span_eq_orth]
  rfl

theorem irreducible_iff (h : Completes C) (a : C.Nonempty) :
    Irreducible C M ↔ ∃ S, First (question S) ∧ M = singleTest S := by
  constructor
  · rintro ⟨p,⟨D,d⟩,w⟩
    obtain ⟨K,k,t,rfl⟩ := (classification h a).mp p
    obtain ⟨S,g,m⟩ := (decomposition ⟨k,t⟩).mp d
    exact ⟨S,singleTest_first.mp ⟨D,m⟩,(w _ (of_legal h a (orth_legal S)) ⟨D,m⟩
      (fun _ i => (decomposition ⟨k,t⟩).mpr ⟨S,g,i⟩)).symm⟩
  rintro ⟨S,v,rfl⟩
  exact first_minimal h a v

#print axioms recover_exchange
#print axioms recover_reversals
#print axioms resolves
#print axioms singleTest_first
#print axioms first_minimal
#print axioms irreducible_iff

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
