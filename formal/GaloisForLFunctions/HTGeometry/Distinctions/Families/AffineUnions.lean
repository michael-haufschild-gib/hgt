import GaloisForLFunctions.HTGeometry.Distinctions.Families.SurvivingPatterns
import GaloisForLFunctions.HTGeometry.Distinctions.TheFirstGapModuloTwo

/-!
# Affine obstructions and their translation directions

Below the first support gap the inputs invisible to all probes form an
affine binary space. On any such space even multiplicities are equivalent
to a geometric dichotomy for each probe. Either it has no retained output
or a single nonzero translation pairs all rows without changing the output.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Records Laws Contrast.Gap Contrast.Margins

variable {I : Type*} {C U : Set (Set I)} {i : I} {S T R D K : Set I}

/-- Closure under ternary symmetric difference in the ambient binary space. -/
def AffineRows (U : Set (Set I)) : Prop :=
  ∀ S ∈ U, ∀ T ∈ U, ∀ R ∈ U, toggle (toggle S T) R ∈ U

/-- A nonzero translation taking U into itself. It is its own inverse. -/
def Direction (U : Set (Set I)) (D : Set I) : Prop :=
  D.Nonempty ∧ ∀ S ∈ U, toggle D S ∈ U

private theorem swap_parity (a b c d : Prop) :
    (¬ ((¬ (a ↔ b)) ↔ ¬ (c ↔ d))) ↔ (¬ ((¬ (a ↔ c)) ↔ ¬ (b ↔ d))) := by
  tauto

private theorem ternary_query {P : Set (Set I)} (q : Query entry P) (S T R : Set I) :
    toggle (toggle S T) R ∈ P ↔ ¬ ((¬ (S ∈ P ↔ T ∈ P)) ↔ R ∈ P) := by
  induction q with
  | full => simp only [Set.mem_univ]; tauto
  | atom i X =>
    simp only [Set.mem_setOf,entry_at,mem_toggle]
    tauto
  | @xor P Q _ _ p q =>
    rw [mem_toggle,p,q,swap_parity]
    rw [swap_parity (S ∈ P) (T ∈ P) (S ∈ Q) (T ∈ Q)]
    simp only [mem_toggle]

private theorem transfer_ternary (s : S ∈ U) (t : T ∈ U) (r : R ∈ U) :
    Transfers entry U (insert (toggle (toggle S T) R) U) := by
  intro P q k
  have e (X) (x : X ∈ insert (toggle (toggle S T) R) U) : X ∈ P ↔ R ∈ P := by
    rcases x with rfl|v
    · rw [ternary_query q,k S s T t]
      tauto
    exact k X v R r
  exact fun X x Y y => (e X x).trans (e Y y).symm

private theorem separates (U : Set (Set I)) : SeparateOn entry U :=
  fun _ _ _ _ e => Set.ext fun j => entry_at.mp (e j)

/-- A sharp capacity bound makes the support affine. Adjoining the sum of
three rows preserves all constant parity queries, so cannot add a row. -/
theorem affine_of_capacity [Finite I] {m : ℕ} (a : Capacity entry U m)
    (p : m ≤ U.ncard) : AffineRows U := by
  intro S s T t R r
  have b := a _ (separates _) (transfer_ternary s t r)
  have e := Set.eq_of_subset_of_ncard_le (Set.subset_insert _ U) (b.trans p)
  exact e.symm ▸ Set.mem_insert (toggle (toggle S T) R) U

/-- The support at the first nonvanishing order is affine or is at least
half again as large as the minimum. -/
theorem affine_gap [Fintype I] {w : Set I → ZMod 2}
    (a : Exact entry w D) :
    3 * 2 ^ D.ncard ≤ 2 * (Contrast.occupied w).ncard ∨
      Contrast.Tight entry w D ∧ AffineRows (Contrast.occupied w) := by
  rcases le_or_gt (3 * 2 ^ D.ncard) (2 * (Contrast.occupied w).ncard) with l|l
  · exact .inl l
  have b := parity_capacity D.ncard w a.2.1 (separates _) l
  exact .inr ⟨a.tight (b.own (separates _)),affine_of_capacity b a.essential.occupied_size⟩

theorem Direction.even [Finite I] (v : Direction U D) : Even U.ncard := by
  letI := Fintype.ofFinite I
  obtain ⟨j,p⟩ := v.1
  let P := {S : Set I | j ∈ S}
  have e : (U ∩ P).ncard = (U ∩ Pᶜ).ncard := by
    refine Set.ncard_congr (fun S _ => toggle D S) ?_ ?_ ?_
    · exact fun S s => ⟨v.2 S s.1,fun q => q (iff_of_true p s.2)⟩
    · intro S T _ _ a
      exact (toggle_twice D S).symm.trans ((congrArg (toggle D) a).trans (toggle_twice D T))
    intro T t
    exact ⟨_,⟨v.2 T t.1,fun q => t.2 (q.mp p)⟩,toggle_twice D T⟩
  have b := split_size U P
  rw [e] at b
  exact ⟨_,b.symm⟩

theorem Direction.fibre (v : Direction U D) (l : D ⊆ K) (T : Set I) :
    Direction {S ∈ U | S ∪ K = T} D := by
  refine ⟨v.1,fun S s => ⟨v.2 S s.1,?_⟩⟩
  rw [← s.2]
  refine Set.ext fun j => ?_
  by_cases p : j ∈ K
  · exact iff_of_true (Or.inr p) (Or.inr p)
  have q : j ∉ D := fun h => p (l h)
  simp only [Set.mem_union,mem_toggle,q,p,false_iff,not_not,or_false]

theorem AffineRows.direction (a : AffineRows U) (s : S ∈ U) (t : T ∈ U) (n : S ≠ T)
    (e : S ∪ K = T ∪ K) : ∃ D ⊆ K, Direction U D := by
  refine ⟨toggle S T,?_,?_,a S s T t⟩
  · refine match_toggle.mp (match_iff.mpr fun j p => ?_)
    have q := Set.ext_iff.mp e j
    exact ⟨fun b => (q.mp (Or.inl b)).resolve_right p,
      fun b => (q.mpr (Or.inl b)).resolve_right p⟩
  exact by_contra fun h => n (Set.ext fun j => by_contra fun b => h ⟨j,b⟩)

/-- This equivalence needs no closure assumption on the output family. -/
theorem AffineRows.probe_iff [Finite I] (a : AffineRows U) (B : Set (Set I)) (K : Set I) :
    (∀ T ∈ B, Even {S ∈ U | S ∪ K = T}.ncard) ↔
      (∀ S ∈ U, S ∪ K ∉ B) ∨ ∃ D ⊆ K, Direction U D := by
  constructor
  · intro h
    by_cases p : ∀ S ∈ U, S ∪ K ∉ B
    · exact .inl p
    push Not at p
    obtain ⟨S,s,t⟩ := p
    right
    by_contra n
    have e : {R ∈ U | R ∪ K = S ∪ K} = {S} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨s,rfl⟩,fun R r =>
        by_contra fun z => n (a.direction r.1 s z r.2)⟩
    have q := h _ t
    rw [e,Set.ncard_singleton] at q
    exact Nat.not_even_one q
  rintro (p|⟨D,l,v⟩) T t
  · have e : {S ∈ U | S ∪ K = T} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun S s => p S s.1 (s.2.symm ▸ t)
    rw [e,Set.ncard_empty]
    exact ⟨0,rfl⟩
  exact (v.fibre l T).even

#print axioms affine_of_capacity
#print axioms affine_gap
#print axioms Direction.even
#print axioms Direction.fibre
#print axioms AffineRows.direction
#print axioms AffineRows.probe_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Families
