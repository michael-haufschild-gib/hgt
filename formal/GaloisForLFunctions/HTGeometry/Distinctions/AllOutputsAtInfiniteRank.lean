import GaloisForLFunctions.HTGeometry.Distinctions.EncodingARestrictedFace

/-!
# At infinite rank every minimum outside record is possible

Arbitrary minimum records on three faces can be pasted at minimum cardinal cost. The set of choices for just the outside already contains a copy of the power set of the original state space.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {N₃ : Triple X}
  {U₃ V₃ : Set (Option Bool × X)} {W : Set (Bool × X)}

/-- Extend by zero whenever none of the three faces applies. -/
def faces (B C D : Set (Set (Bool × X))) : Triple X :=
  supported B (some false) none (some true) ∪
  supported C none (some true) (some false) ∪
  supported D (some false) (some true) none

theorem faces_formula :
    three S T U ∈ faces B C D' ↔ (U = ∅ ∧ two S T ∈ B) ∨ (S = ∅ ∧ two T U ∈ C) ∨
      (T = ∅ ∧ two S U ∈ D') := by
  simp only [faces,supported,Set.mem_setOf_eq,Set.mem_union,left_three,mid_three,right_three,or_assoc]

theorem face_values (b : Joint M B) (c : Joint M C) (d : Joint M D') :
    pair (faces B C D') (some false) none = B ∧
    pair (faces B C D') none (some true) = C ∧
    pair (faces B C D') (some false) (some true) = D' := by
  rw [left_test,right_test,outer_test]
  refine ⟨fun S T => ?_,fun T U => ?_,fun S U => ?_⟩
  · rw [faces_formula]
    refine ⟨?_,fun p => .inl ⟨rfl,p⟩⟩
    rintro (⟨_,q⟩|⟨rfl,q⟩|⟨rfl,q⟩)
    · exact q
    · exact (b.right _).mpr ((c.left _).mp q)
    exact (b.left _).mpr ((d.left _).mp q)
  · rw [faces_formula]
    refine ⟨?_,fun p => .inr (.inl ⟨rfl,p⟩)⟩
    rintro (⟨rfl,q⟩|⟨_,q⟩|⟨rfl,q⟩)
    · exact (c.left _).mpr ((b.right _).mp q)
    · exact q
    exact (c.right _).mpr ((d.right _).mp q)
  rw [faces_formula]
  refine ⟨?_,fun p => .inr (.inr ⟨rfl,p⟩)⟩
  rintro (⟨rfl,q⟩|⟨rfl,q⟩|⟨_,q⟩)
  · exact (d.left _).mpr ((b.left _).mp q)
  · exact (d.right _).mpr ((c.right _).mp q)
  exact q

/-- At infinite rank *every* minimum outer record occurs for *every*
two consecutive minimum records. -/
theorem all_outputs (m : ¬Few M) :
    Outside M B C D' ↔ LeastRank M B ∧ LeastRank M C ∧ LeastRank M D' := by
  refine ⟨Outside.least,?_⟩
  rintro ⟨h,l,v⟩
  obtain ⟨a,b,d⟩ := face_values h.1 l.1 v.1
  refine ⟨_,⟨(least_by_code none).mpr ⟨joint_three h.1 l.1 a b,?_⟩,a,b⟩,d⟩
  have r := ((least_by_code false).mp h).2
  have s := ((least_by_code false).mp l).2
  have t := ((least_by_code false).mp v).2
  exact ((r.supported_face m _ _ _).union m (s.supported_face m _ _ _)).union m
    (t.supported_face m _ _ _)

abbrev States (M : Set (Set X)) := Set.range (profile M)

def state (M : Set (Set X)) (U : Set X) : States M := ⟨_,Set.mem_range_self U⟩

theorem add_tag (m : ¬Few M) :
    ∃ f : Prop → States M → States M, ∀ a b u v, f a u = f b v → (a ↔ b) ∧ u = v := by
  obtain ⟨e⟩ := enough_room m
  refine ⟨fun a u => e (if a then .inr u else .inl (u,u)),fun a b u v p => ?_⟩
  have t := e.injective p
  by_cases l : a <;> by_cases r : b
  · rw [if_pos l,if_pos r] at t
    exact ⟨iff_of_true l r,Sum.inr.inj t⟩
  · rw [if_pos l,if_neg r] at t
    cases t
  · rw [if_neg l,if_pos r] at t
    cases t
  rw [if_neg l,if_neg r] at t
  exact ⟨iff_of_false l r,congrArg Prod.fst (Sum.inl.inj t)⟩

/-- An arbitrary recoding of the profile on samples meeting both copies. -/
def recode (M : Set (Set X)) (Z : Set (States M)) : Set (Set (Bool × X)) :=
  {U | if slice U false = ∅ ∨ slice U true = ∅ then Prod.snd '' U ∈ M
    else state M (Prod.snd '' U) ∈ Z}

theorem recode_minimum (m : ¬Few M) (Z : Set (States M)) : LeastRank M (recode M Z) := by
  apply (least_by_code false).mpr
  constructor
  · intro i S
    have l : slice (port i '' S) false = ∅ ∨ slice (port i '' S) true = ∅ := by
      cases i
      · exact .inr (slice_other (by decide) _)
      exact .inl (slice_other (by decide) _)
    unfold recode
    rw [Set.mem_setOf_eq]
    rw [if_pos l]
    exact (copy_projection M Bool).1 i S
  obtain ⟨f,t⟩ := add_tag m
  let v (U : Set (Bool × X)) := f (slice U false = ∅)
    (f (slice U true = ∅) (state M (Prod.snd '' U)))
  apply Within.by_code v
  intro U V h
  have l := t (slice U false = ∅) (slice V false = ∅)
    (f (slice U true = ∅) (state M (Prod.snd '' U)))
    (f (slice V true = ∅) (state M (Prod.snd '' V))) h
  have r := t _ _ _ _ l.2
  have q : profile M (Prod.snd '' U) = profile M (Prod.snd '' V) :=
    congrArg Subtype.val r.2
  apply profiles.mpr
  intro W
  have a := add_context q (Prod.snd '' W)
  have b : state M (Prod.snd '' U ∪ Prod.snd '' W) =
      state M (Prod.snd '' V ∪ Prod.snd '' W) := Subtype.ext a
  simp only [recode,Set.mem_setOf_eq,Set.image_union,slice_union,empty_parts,l.1,r.1,b,same_mark a]

theorem move_off (m : ¬Few M) (d : States M) :
    ∃ u : States M → States M, Function.Injective u ∧ ∀ x, u x ≠ d := by
  obtain ⟨f,l⟩ := add_tag m
  let u := fun p => if f True p = d then f False p else f True p
  have a (p) : ∃ t, u p = f t p := by
    unfold u
    split
    · exact ⟨False,rfl⟩
    exact ⟨True,rfl⟩
  refine ⟨u,?_,?_⟩
  · intro x y h
    obtain ⟨p,b⟩ := a x
    obtain ⟨q,c⟩ := a y
    exact (l _ _ _ _ (b.symm.trans (h.trans c))).2
  intro x h
  unfold u at h
  split at h
  · rename_i z
    exact (l _ _ _ _ (z.trans h.symm)).1.mp trivial
  exact ‹f True x ≠ d› h

theorem read_recode (Z : Set (States M)) (t : S ≠ ∅) :
    two S S ∈ recode M Z ↔ state M S ∈ Z := by
  have u : Prod.snd '' two S S = S := by
    rw [two,Set.image_union,← Set.image_comp,← Set.image_comp]
    change id '' S ∪ id '' S = S
    rw [Set.image_id,Set.union_self]
  simp only [recode,Set.mem_setOf_eq,left_two,right_two,u,t,or_self,if_false]

/-- If there are infinitely many states, the possible outputs include
a distinct choice for every subset of that state space. -/
theorem independent_recodings (m : ¬Few M) :
    ∃ F : Set (States M) → Set (Set (Bool × X)), Function.Injective F ∧
      ∀ Z, LeastRank M (F Z) := by
  obtain ⟨u,l,b⟩ := move_off m (state M ∅)
  refine ⟨fun Z => recode M (u '' Z),?_,fun _ => recode_minimum m _⟩
  have a (Z : Set (States M)) (x : States M) : u x ∈ u '' Z ↔ x ∈ Z :=
    ⟨by rintro ⟨y,t,e⟩; exact l e ▸ t,fun t => ⟨x,t,rfl⟩⟩
  intro Z W e
  apply Set.ext
  intro x
  obtain ⟨S,r⟩ := (u x).property
  have p : state M S = u x := Subtype.ext r
  have t : S ≠ ∅ := fun h => b x (p.symm.trans (congrArg _ h))
  change recode M (u '' Z) = recode M (u '' W) at e
  rw [← a,← a W,← p,← read_recode _ t,← read_recode _ t,e]

#print axioms faces_formula
#print axioms face_values
#print axioms all_outputs
#print axioms add_tag
#print axioms recode_minimum
#print axioms move_off
#print axioms read_recode
#print axioms independent_recodings

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
