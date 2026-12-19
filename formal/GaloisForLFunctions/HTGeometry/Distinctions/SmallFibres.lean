import GaloisForLFunctions.HTGeometry.Distinctions.SmallSupports
import Mathlib.Tactic.Tauto

/-!
# Two explanations or three

A four-point support with two copies of each answer has exactly
two irredundant covers. A three-point support with three answers
has exactly three. Both statements quantify over all sets of moves.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X} {x y z w : X} {A : Set (Move f)}

theorem Move.mk_val (n : f x ≠ f y) : (Move.make n).val = {x,y} := rfl

theorem Move.rev (n : f x ≠ f y) : Move.make n.symm = Move.make n :=
  Subtype.ext (Set.pair_comm y x)

theorem Move.fork (n : f x ≠ f y) (m : f x ≠ f z) (p : y ≠ z) :
    Move.make n ≠ Move.make m := by
  intro e
  have k := congrArg Subtype.val e
  rw [mk_val,mk_val,Set.pair_eq_pair_iff] at k
  exact k.elim (fun r => p r.2) (fun r => n (congrArg f r.2.symm))

private theorem choices (h : A ∈ explanations f s) (p : x ∈ s)
    (n : f x ≠ f y) (m : f x ≠ f z)
    (only : ∀ t ∈ s, f x ≠ f t → t = y ∨ t = z) :
    Move.make n ∈ A ∨ Move.make m ∈ A := by
  obtain ⟨a,u,v⟩ := show x ∈ extent A by rwa [h.1]
  have r := Move.partner v
  have k := Move.site v
  rcases only _ (explained_inside h u r.1) r.2.symm with e|e
  · exact .inl ((show a = Move.make n from Subtype.ext (by rw [k,e]; rfl)) ▸ u)
  exact .inr ((show a = Move.make m from Subtype.ext (by rw [k,e]; rfl)) ▸ u)

theorem triangle_fibre (i : f x ≠ f y) (j : f x ≠ f z) (k : f y ≠ f z) :
    explanations f {x,y,z} =
      {{Move.make i,Move.make j},{Move.make i,Move.make k},{Move.make j,Move.make k}} := by
  have p : extent {Move.make i,Move.make j} = {x,y,z} := by
    ext
    simp only [extent_pair,Move.mk_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have q : extent {Move.make i,Move.make k} = {x,y,z} := by
    ext
    simp only [extent_pair,Move.mk_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have r : extent {Move.make j,Move.make k} = {x,y,z} := by
    ext
    simp only [extent_pair,Move.mk_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  ext A
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    have u := choices h (by simp : x ∈ ({x,y,z} : Set X)) i j (by
      intro t a b
      exact (Set.mem_insert_iff.mp a).resolve_left fun e => b (congrArg f e.symm))
    have v := choices h (by simp : y ∈ ({x,y,z} : Set X)) i.symm k (by
      intro t a b
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a
      exact a.imp_right fun w => w.resolve_left fun e => b (congrArg f e.symm))
    have w := choices h (by simp : z ∈ ({x,y,z} : Set X)) j.symm k.symm (by
      intro t a b
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a
      exact a.imp_right fun w => w.resolve_right fun e => b (congrArg f e.symm))
    rw [Move.rev i] at v
    rw [Move.rev j,Move.rev k] at w
    by_cases a : Move.make i ∈ A
    · rcases w with b|b
      · exact .inl (h.2 _ (Set.pair_subset_iff.mpr ⟨a,b⟩) p).symm
      exact .inr (.inl (h.2 _ (Set.pair_subset_iff.mpr ⟨a,b⟩) q).symm)
    exact .inr (.inr (h.2 _ (Set.pair_subset_iff.mpr
      ⟨u.resolve_left a,v.resolve_left a⟩) r).symm)
  rintro (rfl|rfl|rfl)
  · exact cover_pair p
  · exact cover_pair q
  exact cover_pair r

theorem square_fibre (u : f x = f y) (v : f z = f w) (i : f x ≠ f z)
    (j : f x ≠ f w) (k : f y ≠ f z) (l : f y ≠ f w) :
    explanations f {x,y,z,w} =
      {{Move.make i,Move.make l},{Move.make j,Move.make k}} := by
  have p : extent {Move.make i,Move.make l} = {x,y,z,w} := by
    ext
    simp only [extent_pair,Move.mk_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have q : extent {Move.make j,Move.make k} = {x,y,z,w} := by
    ext
    simp only [extent_pair,Move.mk_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  ext A
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    have left {a : X} (b : f a = f x) (t : X) (ht : t ∈ ({x,y,z,w} : Set X))
        (e : f a ≠ f t) : t = z ∨ t = w := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|r
      · exact (e b).elim
      · exact (e (b.trans u)).elim
      exact r
    have right {a : X} (b : f a = f z) (t : X) (ht : t ∈ ({x,y,z,w} : Set X))
        (e : f a ≠ f t) : t = x ∨ t = y := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with d|d|rfl|rfl
      · exact .inl d
      · exact .inr d
      · exact (e b).elim
      exact (e (b.trans v)).elim
    have m := choices h (by simp) i j (left rfl)
    have o := choices h (by simp) k l (left u.symm)
    have a := choices h (by simp) i.symm k.symm (right rfl)
    have b := choices h (by simp) j.symm l.symm (right v.symm)
    rw [Move.rev i,Move.rev k] at a
    rw [Move.rev j,Move.rev l] at b
    by_cases g : Move.make i ∈ A ∧ Move.make l ∈ A
    · exact .inl (h.2 _ (Set.pair_subset_iff.mpr g) p).symm
    have t : Move.make j ∈ A ∧ Move.make k ∈ A := by
      by_cases r : Move.make i ∈ A
      · have e : Move.make l ∉ A := fun e => g ⟨r,e⟩
        exact ⟨b.resolve_right e,o.resolve_right e⟩
      exact ⟨m.resolve_left r,a.resolve_left r⟩
    exact .inr (h.2 _ (Set.pair_subset_iff.mpr t) q).symm
  rintro (rfl|rfl)
  · exact cover_pair p
  exact cover_pair q

#print axioms Move.fork
#print axioms triangle_fibre
#print axioms square_fibre

end GaloisForLFunctions.HTGeometry.Distinctions
