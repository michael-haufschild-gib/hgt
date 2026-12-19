import GaloisForLFunctions.HTGeometry.Distinctions.OrderAndGraph

/-!
# All and only finite ordered graphs

Every choice of order and every set of edges is realized by
exactly one natural operation on observable sources which
recovers each individual input. Neither vertices linked in
pairs nor an interaction law were part of the operation type.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

abbrev Orders (I : Type u) := {w : List I // Once w}

def priority (T : Good I) : Orders I := ⟨_,all_inputs T⟩

def precedes (T : Good I) := fun i j => i ∈ earlier (datum T).order j

def encode (T : Good I) := (priority T,graph T)

theorem encode_injective (I : Type u) : Function.Injective (encode (I := I)) := by
  intro T Y e
  have a : (datum T).order = (datum Y).order := congrArg (fun z => z.1.val) e
  have b : graph T = graph Y := congrArg Prod.snd e
  apply datum_injective
  refine Profile.ext a ((full T).trans (full Y).symm) ?_
  funext j
  ext i
  rw [front_iff,front_iff,a,b]

def build (w : Orders I) (E : Set (Slot I)) : Profile I where
  order := w.val
  distinct := w.property.1
  total := Set.univ
  supported := fun i _ => w.property.2 i
  front j := {i ∈ earlier w.val j | joins E i j}
  bounded _ := fun _ p => p.1
  absent i n := (n (w.property.2 i)).elim

theorem specified {T : Good I} {w : Orders I} {E : Set (Slot I)}
    (k : datum T = build w E) : encode T = (w,E) := by
  refine Prod.ext (Subtype.ext (congrArg Profile.order k)) ?_
  change graph T = E
  apply Set.ext
  apply slot_induction
  intro i j n
  rw [← joins_iff n,← joins_iff n,graph_iff,k]
  change (i ∈ earlier w.val j ∧ joins E i j ∨ j ∈ earlier w.val i ∧ joins E j i) ↔ joins E i j
  rw [joins_symm (i := j)]
  exact ⟨fun t => t.elim And.right And.right,fun a =>
    (precedes_total (w.property.2 i) n).imp (fun p => ⟨p,a⟩) (fun p => ⟨p,a⟩)⟩

theorem encode_surjective (I : Type u) : Function.Surjective (encode (I := I)) := by
  rintro ⟨w,E⟩
  obtain ⟨T,e⟩ := (good_data (build w E)).mpr rfl
  exact ⟨T,specified e⟩

def ordered_graphs (I : Type u) : Good I ≃ Orders I × Set (Slot I) :=
  Equiv.ofBijective encode ⟨encode_injective _,encode_surjective _⟩

theorem ext {T S : Good I} (a : ∀ i j, precedes T i j ↔ precedes S i j)
    (b : ∀ i j, joins (graph T) i j ↔ joins (graph S) i j) : T = S := by
  apply encode_injective
  refine Prod.ext (Subtype.ext ?_) ?_
  · refine order_unique (all_inputs T).1 (all_inputs S).1 ⟨?_,funext fun j => Set.ext fun i => a i j⟩
    exact Set.ext fun i => iff_of_true ((all_inputs T).2 i) ((all_inputs S).2 i)
  change graph T = graph S
  apply Set.ext
  apply slot_induction
  exact fun i j n => (joins_iff n).symm.trans ((b i j).trans (joins_iff n))

theorem priority_at (T : Good I) (i j : I) :
    precedes T i j ↔ i ∈ earlier (spelling T.val) j :=
  Set.ext_iff.mp (congrFun (order_spec (spelling T.val)).2.2.symm j) i

#print axioms encode_injective
#print axioms specified
#print axioms encode_surjective
#print axioms ordered_graphs
#print axioms ext
#print axioms priority_at

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
