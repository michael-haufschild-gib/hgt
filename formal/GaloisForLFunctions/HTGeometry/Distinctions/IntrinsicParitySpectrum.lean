import GaloisForLFunctions.HTGeometry.Distinctions.CharactersOfSampleUnion

/-!
# Recovering the spectrum and every contextual answer

A finite parity expansion is unique. Its membership vector is a complete invariant for future answers under pooling, even for an infinite population.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

def Proper (P : Finset (Set (Set X))) := ∀ A ∈ P, Mode A

def sumBits (P : Finset (Set (Set X))) (S : Set X) := ∑ A ∈ P, bit A S

/-- A list of modes without repetitions is interpreted by parity. -/
def mark (P : Finset (Set (Set X))) := {S | sumBits P S ≠ 0}

theorem bit_mark (P : Finset (Set (Set X))) (S : Set X) :
    bit (mark P) S = sumBits P S := by
  rcases two_values (sumBits P S) with h|h <;> simp [bit,mark,h]

def Spectrum (M : Set (Set X)) (P : Finset (Set (Set X))) :=
  Proper P ∧ ∀ S, bit M S = sumBits P S

theorem marked (h : Proper P) : Spectrum (mark P) P := ⟨h,bit_mark P⟩

theorem Spectrum.recover (h : Spectrum M P) : mark P = M :=
  bit_injective (funext fun S => (bit_mark P S).trans (h.2 S).symm)

theorem proper_union (h : Proper P) (g : Proper Q) : Proper (P ∪ Q) := by
  intro A e
  exact (mem_union.mp e).elim (h A) (g A)

theorem padZeros (h : P ⊆ Q) (S : Set X) :
    combination Q id (fun A => (if A ∈ P then (1 : ZMod 2) else 0)) S = sumBits P S := by
  unfold sumBits combination
  rw [← Finset.sum_subset h (f := fun A => (if A ∈ P then (1 : ZMod 2) else 0) * bit (id A) S)
    (fun A _ a => by rw [if_neg a,zero_mul])]
  exact Finset.sum_congr rfl fun A a => by rw [if_pos a,one_mul,id_eq]

theorem Spectrum.unique (h : Spectrum M P) (g : Spectrum M Q) : P = Q := by
  have u : P ⊆ P ∪ Q := Finset.subset_union_left
  have v : Q ⊆ P ∪ Q := Finset.subset_union_right
  have e := coefficient_uniqueness (f := id) (proper_union h.1 g.1)
    (fun _ _ _ _ t => t) (fun S => (padZeros u S).trans
      ((h.2 S).symm.trans ((g.2 S).trans (padZeros v S).symm)))
  apply Finset.ext
  intro A
  constructor
  · intro a
    by_contra b
    exact one_ne_zero (by simpa only [if_pos a,if_neg b] using e A (u a) : (1 : ZMod 2) = 0)
  intro b
  by_contra a
  exact one_ne_zero (by simpa only [if_pos b,if_neg a] using (e A (v b)).symm : (1 : ZMod 2) = 0)

theorem Spectrum.pool (h : Spectrum M P) (S T : Set X) :
    bit M (S ∪ T) = combination P id (fun A => bit A S) T := by
  rw [h.2]
  exact Finset.sum_congr rfl fun A a => (h.1 A a).mul S T

/-- A bit and all its pooled answers can be replaced without loss by
the membership vector on its spectrum. -/
theorem Spectrum.profiles (h : Spectrum M P) :
    profile M S = profile M T ↔ ∀ A ∈ P, S ∈ A ↔ T ∈ A := by
  constructor
  · intro e A a
    exact bit_eq.mp (coefficient_uniqueness (f := id) h.1
      (fun _ _ _ _ t => t) (w := fun B => bit B S) (v := fun B => bit B T)
      (fun U => (h.pool _ U).symm.trans
        ((bit_eq.mpr (Pool.profiles.mp e U)).trans (h.pool _ U))) _ a)
  intro e
  apply Pool.profiles.mpr
  intro U
  apply bit_eq.mp
  rw [h.pool,h.pool]
  exact Finset.sum_congr rfl fun A a => congrArg (· * bit A U) (bit_eq.mpr (e _ a))

theorem Spectrum.few (h : Spectrum M P) : Few M := by
  let c : Set X → Set ↥P := fun S => {A | S ∈ A.val}
  have r (t : Set.range (profile M)) : ∃ S, profile M S = t.val := t.property
  choose rep l using r
  refine Finite.of_injective (fun t => c (rep t)) ?_
  intro t u e
  exact Subtype.ext ((l t).symm.trans ((h.profiles.mpr
    (fun A a => Set.ext_iff.mp e ⟨A,a⟩)).trans (l u)))

theorem Spectrum.hull_iff (h : Spectrum M P) :
    x ∈ hull M S ↔ ∀ A ∈ P, S ∈ A → {x} ∈ A := by
  change profile M (insert x S) = profile M S ↔ _
  rw [← Set.singleton_union,h.profiles]
  refine ⟨fun k A a s => (((h.1 A a).2 _ _).mp ((k A a).mpr s)).1,fun k A a => ?_⟩
  rw [(h.1 A a).2]
  exact ⟨And.right,fun s => ⟨k A a s,s⟩⟩

/-- All samples that make no difference to a given state. -/
def sink (M : Set (Set X)) (T : Set X) :=
  {S | profile M (T ∪ S) = profile M T}

theorem sink_contains (M : Set (Set X)) (T : Set X) : T ∈ sink M T := by
  change profile M (T ∪ T) = _
  rw [Set.union_self]

theorem sink_same (e : profile M S = profile M T) (U : Set X) :
    S ∈ sink M U ↔ T ∈ sink M U := by
  simp only [sink,Set.mem_setOf_eq,combine (rfl : profile M U = profile M U) e]

theorem sink_reflects (e : sink M S = sink M T) : profile M S = profile M T := by
  have f : profile M (S ∪ T) = profile M S :=
    show T ∈ sink M S from e.symm ▸ sink_contains M T
  have g : profile M (T ∪ S) = profile M T :=
    show S ∈ sink M T from e ▸ sink_contains M S
  rw [Set.union_comm] at g
  exact f.symm.trans g

theorem sink_mode (M : Set (Set X)) (U : Set X) : Mode (sink M U) := by
  unfold Mode sink
  simp only [Set.mem_setOf_eq,Set.union_empty,true_and]
  intro S T
  constructor
  · intro h
    have e := (add_context h S).symm
    have g := (add_context h T).symm
    rw [Set.union_assoc,Set.union_comm (S ∪ T) S,← Set.union_assoc S S T,Set.union_self] at e
    rw [Set.union_assoc,Set.union_assoc S,Set.union_self] at g
    exact ⟨e.trans h,g.trans h⟩
  rintro ⟨e,g⟩
  rw [← Set.union_assoc,add_context e,g]

def representative (s : States M) := s.property.choose

theorem represents_state (s : States M) : profile M (representative s) = s.val :=
  s.property.choose_spec

/-- There is one possible character for each state. -/
def modeAt (s : States M) := sink M (representative s)

theorem modeAt_injective (M : Set (Set X)) :
    Function.Injective (modeAt (M := M)) := by
  intro s t e
  exact Subtype.ext ((represents_state s).symm.trans
    ((sink_reflects e).trans (represents_state t)))

theorem combination_equal (R : Finset (States M)) (w : States M → ZMod 2)
    (e : profile M S = profile M T) :
    combination R modeAt w S = combination R modeAt w T := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (w i * ·) (bit_eq.mpr (sink_same e (representative i)))

theorem all_coefficients [Fintype (States M)] (M' : Set (Set X))
    (h : ∀ S T, profile M S = profile M T → (S ∈ M' ↔ T ∈ M')) :
    ∃ w, ∀ S, combination univ (modeAt (M := M)) w S = bit M' S := by
  let L : (States M → ZMod 2) → (States M → ZMod 2) :=
    fun w s => combination univ modeAt w (representative s)
  have c (S : Set X) (w : States M → ZMod 2) :
      L w (state M S) = combination univ modeAt w S :=
    combination_equal _ _ (represents_state (state M S))
  have inj : Function.Injective L := by
    intro w v e
    funext s
    exact coefficient_uniqueness (f := modeAt) (fun _ _ => sink_mode _ _)
      (fun _ _ _ _ b => modeAt_injective M b) (R := univ) (w := w) (v := v)
      (fun S => (c S w).symm.trans ((congrFun e _).trans (c S v))) s (mem_univ s)
  obtain ⟨w,e⟩ := Finite.surjective_of_injective inj (fun s => bit M' (representative s))
  exact ⟨w,fun S => (c S w).symm.trans ((congrFun e _).trans
    (bit_eq.mpr (h _ _ (represents_state (state M S)))))⟩

theorem weighted_support (h : ∀ i ∈ R, Mode (f i)) (d : Function.Injective f)
    (b : ∀ S, combination R f w S = bit M S) :
    Spectrum M ((R.filter fun i => w i ≠ 0).image f) := by
  constructor
  · intro A a
    obtain ⟨i,t,rfl⟩ := mem_image.mp a
    exact h i (mem_filter.mp t).1
  intro S
  rw [← b,sumBits,Finset.sum_image d.injOn,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases two_values (w i) with t|t <;> simp [t]

/-- Existence and uniqueness, with no finiteness condition on the
underlying population. -/
theorem spectrum_iff : (∃! P, Spectrum M P) ↔ Few M := by
  refine ⟨fun ⟨_,h,_⟩ => h.few,fun k => ?_⟩
  haveI : Finite (States M) := k
  letI := Fintype.ofFinite (States M)
  obtain ⟨w,t⟩ := all_coefficients (M := M) M (fun _ _ => same_mark)
  have h := weighted_support (fun _ _ => sink_mode _ _) (modeAt_injective M) t
  exact ⟨_,h,fun _ g => g.unique h⟩

#print axioms bit_mark
#print axioms marked
#print axioms Spectrum.recover
#print axioms proper_union
#print axioms padZeros
#print axioms Spectrum.unique
#print axioms Spectrum.pool
#print axioms Spectrum.profiles
#print axioms Spectrum.few
#print axioms Spectrum.hull_iff

#print axioms sink_contains
#print axioms sink_same
#print axioms sink_reflects
#print axioms sink_mode
#print axioms represents_state
#print axioms modeAt_injective
#print axioms combination_equal
#print axioms all_coefficients
#print axioms weighted_support
#print axioms spectrum_iff

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
