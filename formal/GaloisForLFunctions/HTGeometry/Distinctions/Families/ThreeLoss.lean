import GaloisForLFunctions.HTGeometry.Distinctions.Families.ThinTransversals

/-!
# Sharpness of the transversal bound

Take a front and a back copy of an arbitrary finite set. Besides the
empty row, each nonempty front trace occurs with the whole back. Each
front singleton also occurs with its own back position omitted. At
least three front positions give a minimal transversal consisting
entirely of rare columns.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.ThreeLoss

variable {I : Type*} {x y a : I} {S T : Set I}

def block (S T : Set I) : Set (I ⊕ I) := {z | Sum.elim (· ∈ S) (· ∈ T) z}

def ordinary (S : Set I) := if S = ∅ then (∅ : Set (I ⊕ I)) else block S Set.univ

def extra (a : I) := block {a} {a}ᶜ

def front (I : Type*) : Set (I ⊕ I) := Set.range Sum.inl

def family (I : Type*) : Set (Set (I ⊕ I)) :=
  Set.range ordinary ∪ Set.range extra

theorem front_ordinary : Sum.inl x ∈ ordinary S ↔ x ∈ S := by
  by_cases e : S = ∅
  · subst S
    rw [ordinary,if_pos rfl]
    exact iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)
  rw [ordinary,if_neg e]
  exact Iff.rfl

theorem front_extra : Sum.inl x ∈ extra a ↔ x = a := Iff.rfl

theorem back_extra : Sum.inr x ∈ extra a ↔ x ≠ a := Iff.rfl

theorem ordinary_injective : Function.Injective (ordinary (I := I)) := by
  intro S T e
  exact Set.ext fun i => front_ordinary.symm.trans
    ((Set.ext_iff.mp e (Sum.inl i)).trans front_ordinary)

theorem extra_injective : Function.Injective (extra (I := I)) :=
  fun _ _ e => front_extra.mp ((Set.ext_iff.mp e _).mp (front_extra.mpr rfl))

theorem disjoint : Disjoint (Set.range (ordinary (I := I))) (Set.range extra) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨S,rfl⟩ ⟨a,e⟩
  have p : a ∈ S := front_ordinary.mp (e ▸ (show Sum.inl a ∈ extra a from rfl))
  have n := Set.nonempty_iff_ne_empty.mp (show S.Nonempty from ⟨a,p⟩)
  have t : Sum.inr a ∈ ordinary S := by rw [ordinary,if_neg n]; exact Set.mem_univ a
  exact (back_extra.mp (e.symm ▸ t)) rfl

theorem empty_row (I : Type*) : ∅ ∈ family I :=
  Or.inl ⟨∅,if_pos rfl⟩

private theorem full_union {U V : Set I} (p : S.Nonempty)
    (e : U ∪ V = Set.univ) : block S U ∪ block T V ∈ family I := by
  obtain ⟨a,h⟩ := p
  have m : (S ∪ T).Nonempty := ⟨a,Or.inl h⟩
  refine Or.inl ⟨S ∪ T,?_⟩
  rw [ordinary,if_neg (Set.nonempty_iff_ne_empty.mp m)]
  refine Set.ext fun z => ?_
  cases z with
  | inl i => exact Iff.rfl
  | inr i => exact (Set.ext_iff.mp e i).symm

private theorem by_ordinary (S : Set I) {R : Set (I ⊕ I)} (r : R ∈ family I) :
    ordinary S ∪ R ∈ family I := by
  by_cases a : S = ∅
  · rw [ordinary,if_pos a,Set.empty_union]
    exact r
  rw [ordinary,if_neg a]
  have p := Set.nonempty_iff_ne_empty.mpr a
  rcases r with ⟨T,rfl⟩|⟨i,rfl⟩
  · by_cases b : T = ∅
    · rw [ordinary,if_pos b,Set.union_empty]
      exact Or.inl ⟨S,if_neg a⟩
    rw [ordinary,if_neg b]
    exact full_union p (Set.univ_union _)
  exact full_union p (Set.univ_union _)

theorem closed (I : Type*) : UnionClosed (family I) := by
  rintro _ (⟨S,rfl⟩|⟨a,rfl⟩) R r
  · exact by_ordinary S r
  rcases r with ⟨T,rfl⟩|⟨b,rfl⟩
  · rw [Set.union_comm]
    exact by_ordinary T (Or.inr ⟨a,rfl⟩)
  by_cases e : a = b
  · subst b
    rw [Set.union_self]
    exact Or.inr ⟨a,rfl⟩
  have t : ({a}ᶜ ∪ {b}ᶜ : Set I) = Set.univ := Set.ext fun i =>
    ⟨fun _ => Set.mem_univ _,fun _ => or_iff_not_imp_left.mpr fun l v =>
      l (fun w => e ((show i = a from w).symm.trans v))⟩
  exact full_union ⟨a,rfl⟩ t

theorem hits (I : Type*) : Hits (family I) (front I) := by
  rintro _ (⟨S,rfl⟩|⟨a,rfl⟩) n
  · have p : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
      (Set.nonempty_iff_ne_empty.mp n) (if_pos e)
    obtain ⟨i,m⟩ := p
    exact ⟨Sum.inl i,⟨i,rfl⟩,front_ordinary.mpr m⟩
  exact ⟨Sum.inl a,⟨a,rfl⟩,front_extra.mpr rfl⟩

theorem irredundant (I : Type*) : Irredundant (family I) (front I) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨extra a,Or.inr ⟨a,rfl⟩,front_extra.mpr rfl,?_⟩
  rintro _ ⟨b,rfl⟩ p
  exact congrArg Sum.inl (front_extra.mp p)

variable [Finite I]

theorem size (I : Type*) [Finite I] :
    (family I).ncard = 2 ^ Nat.card I + Nat.card I := by
  rw [family,Set.ncard_union_eq disjoint,Set.ncard_range_of_injective ordinary_injective,
    Set.ncard_range_of_injective extra_injective]
  have e := Set.ncard_powerset (Set.univ : Set I)
  rw [Set.powerset_univ,Set.ncard_univ,Set.ncard_univ] at e
  rw [e]

private theorem ordinary_half (x : I) :
    2 * frequency (Set.range ordinary) (Sum.inl x) =
      (Set.range (ordinary (I := I))).ncard := by
  let A := {S : Set I | x ∈ S}
  have p : affirmative (Set.range ordinary) (Sum.inl x) = ordinary '' A := by
    refine Set.ext fun R => ⟨?_,?_⟩
    · rintro ⟨⟨S,rfl⟩,s⟩
      exact ⟨S,(front_ordinary (x := x) (S := S)).mp s,rfl⟩
    rintro ⟨S,s,rfl⟩
    exact ⟨⟨S,rfl⟩,front_ordinary.mpr s⟩
  have q : negative (Set.range ordinary) (Sum.inl x) = ordinary '' Aᶜ := by
    refine Set.ext fun R => ⟨?_,?_⟩
    · rintro ⟨⟨S,rfl⟩,s⟩
      exact ⟨S,fun m => s (front_ordinary.mpr m),rfl⟩
    rintro ⟨S,s,rfl⟩
    exact ⟨⟨S,rfl⟩,fun m => s ((front_ordinary (x := x) (S := S)).mp m)⟩
  have b : Aᶜ.ncard = A.ncard := by
    refine Set.ncard_congr (fun S _ => insert x S) (fun S _ => Set.mem_insert _ _) ?_ ?_
    · exact fun S T s t e => (Set.insert_sdiff_self_of_notMem (show x ∉ S from s)).symm.trans
        ((congrArg (fun R => R \ {x}) e).trans (Set.insert_sdiff_self_of_notMem (show x ∉ T from t)))
    exact fun S s => ⟨S \ {x},fun v => v.2 rfl,
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem s)⟩
  have e := frequency_add_negative (Set.range ordinary) (Sum.inl x)
  change (affirmative (Set.range ordinary) (Sum.inl x)).ncard + _ = _ at e
  change 2 * (affirmative (Set.range ordinary) (Sum.inl x)).ncard = _
  rw [p,q,ordinary_injective.injOn.ncard_image,ordinary_injective.injOn.ncard_image,b] at e
  rw [p,ordinary_injective.injOn.ncard_image]
  omega

/-- Each front column gains exactly one vote on adjoining the extra rows. -/
theorem front_count (x : I) :
    2 * frequency (family I) (Sum.inl x) + Nat.card I = (family I).ncard + 2 := by
  let A := affirmative (Set.range ordinary) (Sum.inl x)
  have p : affirmative (family I) (Sum.inl x) = A ∪ {extra x} := by
    refine Set.ext fun R => ⟨?_,?_⟩
    · rintro ⟨r|⟨a,rfl⟩,s⟩
      · exact Or.inl ⟨r,s⟩
      exact Or.inr (congrArg extra (front_extra.mp s).symm)
    rintro (⟨r,s⟩|rfl)
    · exact ⟨Or.inl r,s⟩
    exact ⟨Or.inr ⟨x,rfl⟩,front_extra.mpr rfl⟩
  have d : Disjoint A {extra x} :=
    Set.disjoint_left.mpr fun _ r h =>
      Set.disjoint_left.mp disjoint r.1 ⟨x,(show _ = extra x from h).symm⟩
  have b : 2 * A.ncard = (Set.range (ordinary (I := I))).ncard := ordinary_half x
  change 2 * (affirmative (family I) (Sum.inl x)).ncard + _ = _
  rw [p,Set.ncard_union_eq d,Set.ncard_singleton,family,Set.ncard_union_eq disjoint,
    Set.ncard_range_of_injective extra_injective]
  omega

theorem back_count (x : I) :
    frequency (family I) (Sum.inr x) + 2 = (family I).ncard := by
  have p : negative (family I) (Sum.inr x) = {∅,extra x} := by
    refine Set.ext fun R => ⟨?_,?_⟩
    · rintro ⟨(⟨S,rfl⟩|⟨a,rfl⟩),s⟩
      · by_cases e : S = ∅
        · exact Or.inl (if_pos e)
        exact (s (by rw [ordinary,if_neg e]; exact Set.mem_univ x)).elim
      have e : x = a := by_contra fun h => s (back_extra.mpr h)
      exact Or.inr (congrArg extra e.symm)
    rintro (rfl|rfl)
    · exact ⟨empty_row I,Set.notMem_empty _⟩
    exact ⟨Or.inr ⟨x,rfl⟩,fun h => back_extra.mp h rfl⟩
  have n : ∅ ≠ extra x := fun v => Set.notMem_empty (Sum.inl x)
    (v.symm ▸ (front_extra.mpr (show x = x from rfl)))
  rw [← frequency_add_negative (family I) (Sum.inr x),p,Set.ncard_pair n]

#print axioms front_ordinary
#print axioms front_extra
#print axioms back_extra
#print axioms ordinary_injective
#print axioms extra_injective
#print axioms disjoint
#print axioms empty_row
#print axioms closed
#print axioms hits
#print axioms irredundant
#print axioms size
#print axioms front_count
#print axioms back_count

end GaloisForLFunctions.HTGeometry.Distinctions.Families.ThreeLoss
