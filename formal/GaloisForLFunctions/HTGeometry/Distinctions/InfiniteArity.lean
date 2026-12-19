import GaloisForLFunctions.HTGeometry.Distinctions.GlobalCompatibility
import GaloisForLFunctions.HTGeometry.Distinctions.PrimitiveExchange

/-!
# When finite tests miss the entire obstruction

An infinite class with another infinite class provides a family of
singletons whose every finite subfamily can change, while the whole
family cannot. With two equally large classes the first failure occurs
exactly at their common cardinal, however large.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal
variable {X Y : Type*} {f : X → Y} {A B : Set (Set X)} {s : Set X} {c : Y}

/-- All selected singletons of one answer. -/
def oneClass (f : X → Y) (c : Y) : Set (Set X) := (fun x => ({x} : Set X)) '' {x | f x = c}

theorem oneClass_size (f : X → Y) (c : Y) : #(oneClass f c) = #(Fibre f c) :=
  Cardinal.mk_image_eq_of_injOn _ _ (fun _ _ _ _ e => Set.singleton_injective e)

theorem oneClass_restrict (p : A ⊆ oneClass f c) :
    (∀ x ∈ ⋃₀ A, f x = c) ∧ #(⋃₀ A) ≤ #A := by
  have r (x : X) (v : x ∈ ⋃₀ A) : f x = c ∧ ({x} : Set X) ∈ A := by
    obtain ⟨s,t,u⟩ := v
    obtain ⟨z,w,rfl⟩ := p t
    rw [Set.mem_singleton_iff] at u
    exact u.symm ▸ (show f z = c ∧ ({z} : Set X) ∈ A from ⟨w,t⟩)
  let k : (⋃₀ A) → A := fun x => ⟨{x.val},(r _ x.property).2⟩
  exact ⟨fun _ t => (r _ t).1,Cardinal.mk_le_of_injective (f := k) fun _ _ e =>
    Subtype.ext (Set.singleton_injective (congrArg (fun z : A => z.val) e))⟩

theorem oneClass_atoms (m : Mobile f c) : AtomsOf f (oneClass f c) := by
  rintro _ ⟨x,p,rfl⟩
  exact singleton_atom (by rw [show f x = c from p]; exact m)

theorem oneClass_impossible (m : Mobile f c) : ¬ Global f (⋃₀ oneClass f c) := by
  intro v
  obtain ⟨x⟩ := @Infinite.nonempty _ m.1
  have all (a : Fibre f c) : a.val ∈ ⋃₀ oneClass f c :=
    ⟨{a.val},⟨a.val,a.property,rfl⟩,rfl⟩
  have b := v.full_exterior (mono_dominates (oneClass_restrict Set.Subset.rfl).1 ⟨_,all x⟩)
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp b.2
  exact (j x).property (all (j x).val)

theorem oneClass_small (m : Mobile f c) (p : A ⊆ oneClass f c)
    (k : #A < #(Fibre f c)) (b : #A ≤ #(Receivers f c)) : GlobalJoint f A := by
  intro B l
  obtain ⟨t,d⟩ := oneClass_restrict (l.trans p)
  have a := d.trans (Cardinal.mk_le_mk_of_subset l)
  let u := {x : Fibre f c | x.val ∈ ⋃₀ B}
  have e : #u ≤ #(⋃₀ B) := Cardinal.mk_le_of_injective
    (f := fun x : u => (⟨x.val.val,x.property⟩ : (⋃₀ B)))
    (fun _ _ w => Subtype.ext (Subtype.ext (congrArg (fun z : (⋃₀ B) => z.val) w)))
  have h : Absorbs f (⋃₀ B) c := by
    refine ⟨m.1,le_of_not_gt fun r => ?_,(Cardinal.mk_subtype_le _).trans (a.trans b)⟩
    exact (Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp m.1) ((e.trans a).trans_lt k) r).ne
      (Cardinal.mk_sum_compl u)
  exact h.mono_support t

theorem oneClass_finite (m : Mobile f c) (p : A ⊆ oneClass f c)
    (k : A.Finite) : GlobalJoint f A := by
  haveI : Finite A := Set.finite_coe_iff.mpr k
  exact oneClass_small m p (Cardinal.mk_lt_aleph0.trans_le (Cardinal.infinite_iff.mp m.1))
    (Cardinal.mk_lt_aleph0.le.trans (Cardinal.infinite_iff.mp (receivers_infinite m.2)))

/-- Every pair is enough as long as only ordinary crossings occur. -/
theorem pair_test (k : ∀ y, ¬ Mobile f y) (h : AtomsOf f A)
    (p : ∀ s ∈ A, ∀ t ∈ A, Global f (s ∪ t)) : GlobalJoint f A := by
  apply (global_joint_iff h).mpr
  constructor
  · rw [flag f]
    intro a u b v t
    have w := (p _ u _ v).local_if_still (fun x _ => k (f x))
    rw [← extent_pair] at w
    exact t.elim id fun n => (n (joint_pair.mpr w)).elim
  rintro y ⟨x,q,_⟩
  exact (k _ (global_singleton.mp (h _ q).2.1)).elim

/-- A compactness dichotomy. If finite tests suffice then pairs suffice. -/
theorem finitary_iff (f : X → Y) :
    (∀ A, AtomsOf f A → (∀ B ⊆ A, B.Finite → Global f (⋃₀ B)) → GlobalJoint f A) ↔
      ∀ c, ¬ Mobile f c := by
  constructor
  · intro t c m
    have p := t _ (oneClass_atoms m) fun _ l k =>
      oneClass_finite m l k _ Set.Subset.rfl
    exact oneClass_impossible m (p _ Set.Subset.rfl)
  intro k A h p
  apply pair_test k h
  intro s u t v
  have w := p {s,t} (Set.pair_subset_iff.mpr ⟨u,v⟩) ((Set.finite_singleton t).insert s)
  rwa [Set.sUnion_insert,Set.sUnion_singleton] at w

/-- The failure can begin at any prescribed infinite size. -/
theorem prescribed_failure (T : Type*) [Infinite T] :
    ∃ (g : T ⊕ T → Bool) (D : Set (Set (T ⊕ T))),
      First g ∧ AtomsOf g D ∧ #D = #T ∧ ¬ Global g (⋃₀ D) ∧
      ∀ B ⊆ D, #B < #T → GlobalJoint g B := by
  let g : T ⊕ T → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let l : T → Fibre g false := fun x => ⟨.inl x,rfl⟩
  let r : T → Fibre g true := fun x => ⟨.inr x,rfl⟩
  have il : Function.Injective l := fun _ _ e =>
    Sum.inl.inj (congrArg (fun a : Fibre g false => a.val) e)
  have ir : Function.Injective r := fun _ _ e =>
    Sum.inr.inj (congrArg (fun a : Fibre g true => a.val) e)
  have sl : Function.Surjective l := by
    rintro ⟨x|x,p⟩
    · exact ⟨x,rfl⟩
    exact (Bool.false_ne_true p.symm).elim
  have e := Cardinal.mk_congr (Equiv.ofBijective l ⟨il,sl⟩)
  have inf := Infinite.of_injective r ir
  have m : Mobile g false := mobile_iff.mpr
    ⟨Infinite.of_injective l il,true,Ne.symm Bool.false_ne_true,inf⟩
  let j : T → Receivers g false := fun x => ⟨.inr x,Ne.symm Bool.false_ne_true,inf⟩
  have b : #T ≤ #(Receivers g false) := Cardinal.mk_le_of_injective (f := j)
    (fun _ _ k => Sum.inr.inj (congrArg (fun a : Receivers g false => a.val) k))
  obtain ⟨o⟩ := Infinite.nonempty T
  refine ⟨g,_,first_iff.mpr ⟨.inl o,.inr o,Bool.false_ne_true,?_⟩,
    oneClass_atoms m,(oneClass_size g false).trans e.symm,oneClass_impossible m,?_⟩
  · rintro (x|x)
    · exact .inl rfl
    exact .inr rfl
  exact fun _ l p => oneClass_small m l (p.trans_eq e) (p.le.trans b)

#print axioms oneClass_impossible
#print axioms oneClass_small
#print axioms pair_test
#print axioms finitary_iff
#print axioms prescribed_failure

end GaloisForLFunctions.HTGeometry.Distinctions
