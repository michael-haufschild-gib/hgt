import GaloisForLFunctions.HTGeometry.Distinctions.Physics.FixedOrder

/-!
# Sharp cutoff for identifying independent interaction families

Any fixed pair separates at its least mutual exposure. Every differing
nonempty face of size d supplies an order 2^(d−1) upper bound, with no
hereditary assumption. On n sites the worst case is exactly 2^(n−1).
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {K L : Finset (Finset V)}
  {c d w : Finset V → ℝ} {m : ℕ}

private theorem exposed_visible {s : Finset V} (h : Visible m s) (n : s ∉ K) :
    Exposes K m s := by
  refine ⟨contrast s,contrast_realizes h,?_,?_⟩
  · intro t b
    rw [tally_contrast,if_neg (fun e : t = s => n (e ▸ b))]
  rw [tally_contrast,if_pos rfl]
  exact pow_ne_zero _ (by decide)

private theorem same_nonempty (h : ∀ s, s.Nonempty → (s ∈ K ↔ s ∈ L))
    (s : Finset V) (a : s ∈ L) : ¬Exposes K m s := by
  rintro ⟨z,r,b,n⟩
  by_cases e : s = ∅
  · subst s
    rw [tally_empty] at n
    exact n (spectralCharacterBalanced_of_replicaRealizes r)
  exact n (b s ((h s (nonempty_iff_ne_empty.mpr e)).mpr a))

/-- All differences on visible faces are resolved, even with sparse interactions. -/
theorem detects_visible (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (h : ReadsFamilies w m) (eq : SameLimit (energy K c) (energy L d) w m)
    (s : Finset V) (a : Visible m s) : s ∈ K ↔ s ∈ L := by
  have e := (records_iff hc hd).mp ((h K L c d hc hd).mp eq) s
  refine ⟨fun b => by_contra fun n => ?_,fun b => by_contra fun n => ?_⟩
  · exact e (.inr ⟨b,exposed_visible a n⟩)
  exact e (.inl ⟨b,exposed_visible a n⟩)

private theorem same_of_support (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (h : ReadsFamilies w m) (eq : ∀ s, s.Nonempty → (s ∈ K ↔ s ∈ L)) :
    SameLimit (energy K c) (energy L d) w m := by
  apply (h K L c d hc hd).mpr
  apply (records_iff hc hd).mpr
  intro s x
  rcases x with ⟨a,n⟩|⟨a,n⟩
  · exact same_nonempty eq s a n
  exact same_nonempty (fun t u => (eq t u).symm) s a n

/-- Uniform identification of interaction supports up to the additive constant. -/
def Identifies (w : Finset V → ℝ) (m : ℕ) :=
  ∀ (K L : Finset (Finset V)) (c d : Finset V → ℝ),
    LinearIndependent ℚ c → LinearIndependent ℚ d →
      (SameLimit (energy K c) (energy L d) w m ↔
        ∀ s, s.Nonempty → (s ∈ K ↔ s ∈ L))

theorem identifies_iff [Nonempty V] (h : ReadsFamilies w m) :
    Identifies w m ↔ 2 ^ (Fintype.card V - 1) ≤ m := by
  have p : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · intro all
    by_contra! n
    obtain ⟨c,hc⟩ := exists_independent V
    have k : Fintype.card V - 1 < Fintype.card V := by omega
    have e := (full_record_iff k hc hc m).mpr n
    have q := (h _ _ _ _ hc hc).mpr e
    have a := ((all _ _ _ _ hc hc).mp q univ univ_nonempty).mpr (mem_univ _)
    rw [mem_through,card_univ] at a
    omega
  intro b K L c d hc hd
  constructor
  · intro eq s a
    have r := Nat.sub_le_sub_right (card_le_univ s) 1
    exact detects_visible hc hd h eq s ⟨a,(Nat.pow_le_pow_right (by decide : 0 < 2) r).trans b⟩
  exact same_of_support hc hd h

/-- Sharpness includes the choice of the preparation. No positive
state can identify all such models at a smaller order. -/
theorem exact_order [Nonempty V] (m : ℕ) :
    (∃ w : Finset V → ℝ, Preparation w ∧ Identifies w m) ↔
      2 ^ (Fintype.card V - 1) ≤ m := by
  obtain ⟨w,p,test⟩ := one_scalar_each_order V
  rw [← identifies_iff (test m)]
  constructor
  · rintro ⟨v,q,d⟩ K L c f hc hf
    constructor
    · intro eq
      have e := (test m K L c f hc hf).mp eq
      have sub : ∀ z, ResolvedReplicaDetects (energy K c) m z →
          ResolvedReplicaDetects (energy L f) m z := fun _ b => e ▸ b
      exact (d K L c f hc hf).mp ((same_limit_iff _).mpr
        ((scalar_comparison q.1 sub).2.mpr e))
    exact same_of_support hc hf (test m)
  exact fun a => ⟨w,p,a⟩

#print axioms detects_visible
#print axioms identifies_iff
#print axioms exact_order

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
