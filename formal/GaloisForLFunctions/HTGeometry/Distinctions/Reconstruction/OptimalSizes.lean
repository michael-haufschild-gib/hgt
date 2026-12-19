import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Positivity

/-!
# Fewest two-point profiles for reconstruction

For n ≥ 3 the minimum with exact overlap totals is n if three divides n, and n + 1
otherwise. With positivity alone it is ⌈3(n−1)/2⌉. Both bounds count available
profiles, with all pair measurements allowed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges

open Finset

def totalMinimum (n : ℕ) := if n % 3 = 0 then n else n + 1

def bitMinimum (n : ℕ) := (3 * n - 2) / 2

section Lower

variable {X : Type*} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] {x a b : X}

private theorem two_neighbors (p : G.Adj x a) (q : G.Adj x b) :
    ({a, b} : Finset X) ⊆ G.neighborFinset x := by
  rw [insert_subset_iff, singleton_subset_iff, G.mem_neighborFinset, G.mem_neighborFinset]
  exact ⟨p, q⟩

private theorem degree_lower (t : TriangleAt G x) : 2 ≤ G.degree x := by
  obtain ⟨a, b, p, q, r⟩ := t
  rw [← G.card_neighborFinset_eq_degree, ← card_pair r.ne]
  exact card_le_card (two_neighbors p q)

private theorem neighbors_eq (p : G.Adj x a) (q : G.Adj x b) (r : G.Adj a b)
    (k : G.degree x = 2) : G.neighborFinset x = {a, b} :=
  (eq_of_subset_of_card_le (two_neighbors p q)
    (by rw [G.card_neighborFinset_eq_degree, card_pair r.ne, k])).symm

private def block (G : SimpleGraph X) [DecidableRel G.Adj] (x : X) :=
  insert x (G.neighborFinset x)

/-- At degree two, a triangle is already a whole component. -/
private theorem block_equal (t : ∀ x, TriangleAt G x) (k : ∀ x, G.degree x = 2)
    (p : G.Adj x a) : block G x = block G a := by
  obtain ⟨y, z, h, l, m⟩ := t x
  have r := neighbors_eq h l m (k x)
  have ha := (G.mem_neighborFinset x a).mpr p
  rw [r, mem_insert, mem_singleton] at ha
  unfold block
  rw [r]
  rcases ha with rfl | rfl
  · rw [neighbors_eq h.symm m l (k a), insert_comm]
  rw [neighbors_eq l.symm m.symm h (k a), pair_comm y a, insert_comm]

private theorem divides_three (t : ∀ x, TriangleAt G x) (k : ∀ x, G.degree x = 2) :
    3 ∣ Fintype.card X := by
  let B := univ.image (block G)
  have h (x : X) : univ.filter (fun a => block G a = block G x) = block G x := by
    ext a
    rw [mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro e
      rw [← e]
      exact mem_insert_self _ _
    intro u
    rcases mem_insert.mp u with rfl | l
    · rfl
    exact (block_equal t k ((G.mem_neighborFinset _ _).mp l)).symm
  have each : ∀ b ∈ B, (univ.filter (fun a => block G a = b)).card = 3 := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    rw [h, block, card_insert_of_notMem (G.notMem_neighborFinset_self _),
      G.card_neighborFinset_eq_degree, k]
  have maps : Set.MapsTo (block G) (↑(univ : Finset X)) (↑B) :=
    fun _ h => mem_image_of_mem _ h
  exact ⟨B.card, by rw [← card_univ, card_eq_sum_card_fiberwise maps,
    sum_const_nat each, Nat.mul_comm]⟩

private theorem triangle_lower (t : ∀ x, TriangleAt G x) :
    totalMinimum (Fintype.card X) ≤ G.edgeFinset.card := by
  have ge : ∀ x ∈ (univ : Finset X), 2 ≤ G.degree x := fun x _ => degree_lower (t x)
  have s := sum_le_sum ge
  rw [sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, G.sum_degrees_eq_twice_card_edges] at s
  have low : Fintype.card X ≤ G.edgeFinset.card := by omega
  by_cases e : Fintype.card X = G.edgeFinset.card
  · have ht : (∑ _ : X, 2) = ∑ x, G.degree x := by
      rw [sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, e,
        G.sum_degrees_eq_twice_card_edges, Nat.mul_comm]
    have k : ∀ x, G.degree x = 2 :=
      fun x => ((sum_eq_sum_iff_of_le ge).mp ht x (mem_univ x)).symm
    rw [totalMinimum, if_pos (Nat.mod_eq_zero_of_dvd (divides_three t k))]
    exact low
  unfold totalMinimum
  split <;> omega

omit [Fintype X] [DecidableEq X] [DecidableRel G.Adj] in
theorem Common.triangle [Nontrivial X] (h : Common G) (x : X) : TriangleAt G x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨a, p, _⟩ := h x y hy.symm
  obtain ⟨b, q, r⟩ := h x a p.ne.symm
  exact ⟨a, b, p.symm, q.symm, r.symm⟩

/-- The two neighbours of a degree-two point cover the graph and have a common point. -/
private theorem two_cover (h : Common G) (p : G.Adj x a) (q : G.Adj x b)
    (r : G.Adj a b) (k : G.degree x = 2) :
    Fintype.card X + 1 ≤ G.degree a + G.degree b := by
  have u : G.neighborFinset a ∪ G.neighborFinset b = univ := by
    ext z
    rw [mem_union, G.mem_neighborFinset, G.mem_neighborFinset]
    refine iff_of_true ?_ (mem_univ z)
    by_cases e : x = z
    · exact Or.inl (e ▸ p.symm)
    obtain ⟨c, m, l⟩ := h x z e
    have j := (G.mem_neighborFinset x c).mpr m.symm
    rw [neighbors_eq p q r k, mem_insert, mem_singleton] at j
    exact j.elim (fun f => Or.inl (f ▸ l)) (fun f => Or.inr (f ▸ l))
  have i : 0 < (G.neighborFinset a ∩ G.neighborFinset b).card :=
    card_pos.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr p.symm,
      (G.mem_neighborFinset _ _).mpr q.symm⟩⟩
  have s := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [u, card_univ, G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at s
  omega

private theorem common_lower [Nontrivial X] (h : Common G) :
    bitMinimum (Fintype.card X) ≤ G.edgeFinset.card := by
  have ge (x : X) := degree_lower (h.triangle x)
  unfold bitMinimum
  by_cases mark : ∃ x, G.degree x = 2
  · obtain ⟨x, k⟩ := mark
    obtain ⟨a, b, p, q, r⟩ := h.triangle x
    have bound := two_cover h p q r k
    have t : ∀ z ∈ (univ : Finset X), 2 + (if z = a then G.degree a - 2 else 0) +
        (if z = b then G.degree b - 2 else 0) ≤ G.degree z := by
      intro z _
      by_cases u : z = a
      · subst z
        rw [if_pos rfl, if_neg r.ne, add_zero]
        have := ge a
        omega
      rw [if_neg u, add_zero]
      by_cases v : z = b
      · subst z
        rw [if_pos rfl]
        have := ge b
        omega
      rw [if_neg v, add_zero]
      exact ge z
    have s := sum_le_sum t
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq',
      sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, G.sum_degrees_eq_twice_card_edges] at s
    omega
  have t : ∀ z ∈ (univ : Finset X), 3 ≤ G.degree z := by
    intro z _
    have k : G.degree z ≠ 2 := fun e => mark ⟨z, e⟩
    have := ge z
    omega
  have s := sum_le_sum t
  rw [sum_const_nat (m := 3) (fun _ _ => rfl), card_univ, G.sum_degrees_eq_twice_card_edges] at s
  omega

theorem total_lower [Nontrivial X] (h : TotalsDetermine G) :
    totalMinimum (Fintype.card X) ≤ G.edgeFinset.card :=
  triangle_lower (totals_iff.mp h)

theorem bit_lower [Nontrivial X] (h : BitsDetermine G) :
    bitMinimum (Fintype.card X) ≤ G.edgeFinset.card :=
  common_lower (bits_iff.mp h)

end Lower

section Construction

variable {X : Type} [DecidableEq X]

/-- Adjoin a point with exactly the prescribed neighbours. -/
private def adjoin (G : SimpleGraph X) (s : Finset X) : SimpleGraph (Option X) where
  Adj
    | none, none => False
    | none, some x => x ∈ s
    | some x, none => x ∈ s
    | some x, some y => G.Adj x y
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | a)
    · exact id
    exact G.irrefl⟩

variable (G : SimpleGraph X) (s : Finset X)

omit [DecidableEq X] in
private theorem adj_old (x y : X) : (adjoin G s).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

omit [DecidableEq X] in
private theorem adj_new (x : X) : (adjoin G s).Adj none (some x) ↔ x ∈ s := Iff.rfl

omit [DecidableEq X] in
private theorem adj_back (x : X) : (adjoin G s).Adj (some x) none ↔ x ∈ s := Iff.rfl

omit [DecidableEq X] in
private theorem degree_sum [Fintype X] [DecidableRel G.Adj] (x : X) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]

private theorem count_adjoin [Fintype X] [DecidableRel G.Adj] :
    (adjoin G s).edgeFinset.card = G.edgeFinset.card + s.card := by
  have fresh : (adjoin G s).degree none = s.card := by
    rw [degree_sum, Fintype.sum_option, if_neg (adjoin G s).irrefl, zero_add]
    simp [adj_new]
  have old (x : X) :
      (adjoin G s).degree (some x) = (if x ∈ s then 1 else 0) + G.degree x := by
    rw [degree_sum, Fintype.sum_option, degree_sum G]
    simp only [adj_back, adj_old]
  have h := (adjoin G s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, fresh] at h
  simp_rw [old] at h
  rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at h
  have e : (∑ x : X, if x ∈ s then 1 else 0) = s.card := by simp
  rw [e] at h
  omega

/-- Add two adjacent points, each joined to every member of the prescribed set. -/
private def attach := adjoin (adjoin G s) (insert none (s.image some))

private theorem count_attach [Fintype X] [DecidableRel G.Adj] :
    (attach G s).edgeFinset.card = G.edgeFinset.card + 2 * s.card + 1 := by
  unfold attach
  rw [count_adjoin, count_adjoin, card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun _ _ => Option.some.inj)]
  omega

private theorem attach_triangle (hs : s.Nonempty)
    (h : ∀ x, x ∈ s ∨ TriangleAt G x) : ∀ x, TriangleAt (attach G s) x := by
  have corner : (attach G s).Adj none (some none) := mem_insert_self _ _
  have side (x : X) (m : x ∈ s) : (attach G s).Adj none (some (some x)) :=
    mem_insert.mpr (Or.inr (mem_image_of_mem _ m))
  have base (x : X) (m : x ∈ s) : (attach G s).Adj (some none) (some (some x)) := m
  obtain ⟨a, k⟩ := hs
  rintro (_ | _ | x)
  · exact ⟨some none, some (some a), corner, side a k, base a k⟩
  · exact ⟨none, some (some a), corner.symm, base a k, side a k⟩
  rcases h x with m | ⟨y, z, p, q, r⟩
  · exact ⟨none, some none, (side x m).symm, (base x m).symm, corner⟩
  exact ⟨some (some y), some (some z), p, q, r⟩

omit [DecidableEq X] in
private def Hub (G : SimpleGraph X) (a : X) : Prop := ∀ z, z ≠ a → G.Adj a z

private theorem old_hub {a : X} (m : a ∈ s) (h : Hub G a) :
    Hub (attach G s) (some (some a)) := by
  rintro (_ | _ | x) n
  · exact mem_insert.mpr (Or.inr (mem_image_of_mem _ m))
  · exact m
  exact h x fun e => n (e ▸ rfl)

private theorem new_hub [Fintype X] : Hub (attach G univ) none := by
  rintro (_ | _ | x) n
  · exact (n rfl).elim
  · exact mem_insert_self _ _
  exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_univ x)))

omit [DecidableEq X] in
private theorem hub_common {a : X} (h : Hub G a) (t : ∀ x, TriangleAt G x) : Common G := by
  have leg (x : X) : ∃ z, G.Adj z a ∧ G.Adj z x := by
    obtain ⟨y, z, p, q, r⟩ := t x
    by_cases e : y = a
    · exact ⟨z, (h z (e ▸ r.ne.symm)).symm, q.symm⟩
    exact ⟨y, (h y e).symm, p.symm⟩
  intro x y _
  by_cases p : x = a
  · subst x
    exact leg y
  by_cases q : y = a
  · subst y
    obtain ⟨z, r, u⟩ := leg x
    exact ⟨z, u, r⟩
  exact ⟨a, h x p, h y q⟩

end Construction

/-- A finite example with triangle coverage and optionally a universal vertex. -/
private def Example (n m : ℕ) (hub : Bool) :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
    Fintype.card X = n ∧ G.edgeFinset.card = m ∧
    (∀ x, TriangleAt G x) ∧ (hub = true → ∃ a, Hub G a)

private theorem empty_count {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (empty : ∀ x y, ¬G.Adj x y) : G.edgeFinset.card = 0 := by
  have s := G.sum_degrees_eq_twice_card_edges
  have d (x : X) : G.degree x = 0 := by
    rw [degree_sum]
    exact sum_eq_zero fun y _ => if_neg (empty x y)
  simp_rw [d] at s
  rw [sum_const_zero] at s
  omega

private theorem seed (X : Type) [Fintype X] [Nonempty X] :
    Example (Fintype.card X + 2) (2 * Fintype.card X + 1) true := by
  let G : SimpleGraph X := ⊥
  refine ⟨Option (Option X), inferInstance, attach G univ, ?_, ?_, ?_, fun _ =>
    ⟨none, new_hub G⟩⟩
  · rw [Fintype.card_option, Fintype.card_option, add_assoc]
  · rw [count_attach, empty_count G, card_univ, zero_add]
    exact fun _ _ => id
  exact attach_triangle G univ univ_nonempty fun x => Or.inl (mem_univ x)

private theorem with_hub {n m : ℕ} (h : Example n m true) :
    Example (n + 2) (m + 3) true := by
  obtain ⟨X, f, G, hn, hm, t, j⟩ := h
  obtain ⟨a, p⟩ := j rfl
  refine ⟨Option (Option X), inferInstance, attach G {a}, ?_, ?_, ?_, fun _ =>
    ⟨_, old_hub G {a} (mem_singleton_self a) p⟩⟩
  · rw [Fintype.card_option, Fintype.card_option, hn, add_assoc]
  · rw [count_attach, hm, card_singleton]
  exact attach_triangle G {a} ⟨a, mem_singleton_self _⟩ fun x => Or.inr (t x)

private theorem isolated_triangle {n m : ℕ} (h : Example n m false) :
    Example (n + 3) (m + 3) false := by
  obtain ⟨X, f, G, hn, hm, t, _⟩ := h
  refine ⟨Option (Option (Option X)), inferInstance, attach (adjoin G ∅) {none},
    ?_, ?_, ?_, fun e => by contradiction⟩
  · rw [Fintype.card_option, Fintype.card_option, Fintype.card_option, hn]
  · rw [count_attach, count_adjoin, hm, card_empty, card_singleton]
  apply attach_triangle _ _ ⟨none, mem_singleton_self _⟩
  rintro (_ | x)
  · exact Or.inl (mem_singleton_self _)
  obtain ⟨y, z, p, q, r⟩ := t x
  exact Or.inr ⟨some y, some z, p, q, r⟩

private theorem bit_examples (n : ℕ) (h : 3 ≤ n) : Example n (bitMinimum n) true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases p : n = 3
    · subst n
      exact seed Unit
    by_cases q : n = 4
    · subst n
      exact seed Bool
    have e := with_hub (ih (n - 2) (by omega) (by omega))
    rw [show n - 2 + 2 = n by omega,
      show bitMinimum (n - 2) + 3 = bitMinimum n by unfold bitMinimum; omega] at e
    exact e

private theorem total_examples (n : ℕ) (h : 3 ≤ n) : Example n (totalMinimum n) false := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases p : n ≤ 5
    · obtain ⟨X, f, G, hn, hm, t, _⟩ := bit_examples n h
      have e : bitMinimum n = totalMinimum n := by
        rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> decide
      exact ⟨X, f, G, hn, hm.trans e, t, fun e => by contradiction⟩
    have e := isolated_triangle (ih (n - 3) (by omega) (by omega))
    have r : totalMinimum (n - 3) + 3 = totalMinimum n := by
      unfold totalMinimum
      split <;> split <;> omega
    rw [show n - 3 + 3 = n by omega, r] at e
    exact e

/-- A disjoint union of triangles with at most one exceptional component is optimal. -/
theorem total_attained (n : ℕ) (h : 3 ≤ n) :
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
      Fintype.card X = n ∧ G.edgeFinset.card = totalMinimum n ∧ TotalsDetermine G := by
  obtain ⟨X, f, G, hn, hm, t, _⟩ := total_examples n h
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨X, f, G, hn, hm, totals_iff.mpr t⟩

/-- A universal vertex with paired neighbours and at most one path of length two
among its neighbours realizes the minimum for bits. -/
theorem bit_attained (n : ℕ) (h : 3 ≤ n) :
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
      Fintype.card X = n ∧ G.edgeFinset.card = bitMinimum n ∧ BitsDetermine G := by
  obtain ⟨X, f, G, hn, hm, t, j⟩ := bit_examples n h
  obtain ⟨a, p⟩ := j rfl
  exact ⟨X, f, G, hn, hm, bits_iff.mpr (hub_common G p t)⟩

#print axioms total_lower
#print axioms total_attained
#print axioms bit_lower
#print axioms bit_attained

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges
