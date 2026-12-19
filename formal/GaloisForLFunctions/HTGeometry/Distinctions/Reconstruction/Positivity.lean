import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.TriangleCriterion

/-!
# Which overlap measurements can be reduced to a bit?

Every pair of source points must be compared by two incident edges with exactly
those free endpoints. Two observers on at most three answers witness necessity.
Independent errors of half a unit already destroy exact reconstruction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges

open _root_.HTGeometry Statements Tests

variable {X Y Z : Type*} {G : SimpleGraph X} {a b c d x y : X}

/-- Any two different points occur as the free ends of a pair of incident edges. -/
def Common (G : SimpleGraph X) : Prop :=
  ∀ x y, x ≠ y → ∃ z, G.Adj z x ∧ G.Adj z y

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {f : X → Y} {g : X → Z}

def bit (f : X → Y) (a b c d : X) : Prop :=
  0 < finiteOverlapDefectMass (profile a b) (profile c d) f

def SameBits (G : SimpleGraph X) (f : X → Y) (g : X → Z) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d → (bit f a b c d ↔ bit g a b c d)

def BitsDetermine (G : SimpleGraph X) : Prop :=
  ∀ f g : X → Option X, SameBits G f g → read f = read g

theorem recover_bits (t : Common G) (h : SameBits G f g) : read f = read g := by
  apply read_eq_iff.mpr
  intro x y
  by_cases k : x = y
  · simp [k]
  obtain ⟨z, p, q⟩ := t x y k
  exact (exchange_pos f z k).symm.trans ((h z x z y p q).trans (exchange_pos g z k))

private theorem orient₁ (f : X → Y) (a b c d : X) :
    bit f a b c d ↔ bit f b a c d := by
  unfold bit
  rw [mass, mass, first_flip (f a), first_flip a]

private theorem orient₂ (f : X → Y) (a b c d : X) :
    bit f a b c d ↔ bit f a b d c := by
  unfold bit
  rw [mass, mass, second_flip (f a), second_flip a]

private theorem incident (f : X → Y) (z a b : X) :
    bit f z a z b ↔ a ≠ b ∧ f a = f b := by
  by_cases h : a = b
  · subst b
    simp [bit, mass, anchored, hit]
  simp only [bit, exchange_pos f z h, h, ne_eq, not_false_eq_true, true_and]

private theorem disjoint_edges (f : X → Y) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    bit f a b c d ↔ (f a = f c ∨ f a = f d) ∨ (f b = f c ∨ f b = f d) := by
  have z : overlap a b c d = 0 := by
    have h : ¬ 0 < overlap a b c d := by simp [overlap_pos, ac, ad, bc, bd]
    omega
  simp only [bit, mass, z, Nat.cast_zero, sub_zero, Nat.cast_pos, overlap_pos]

end

section Obstruction

/-- Outside two marked points retain one common background answer. -/
def marked (x y a : X) : Prop := a = x ∨ a = y

def background [DecidableEq X] (x y : X) (p : X → X) (a : X) : Option X :=
  if marked x y a then some (p a) else none

private theorem third (ma : marked x y a) (mb : marked x y b) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) : ¬marked x y c := by
  intro mc
  rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;>
    rcases mc with rfl | rfl <;> contradiction

variable [Fintype X] [DecidableEq X]

/-- Disjoint edges see no change under *any* reassignment of the marked answers.
If they have a marked match, their two other endpoints both see the background. -/
private theorem disjoint_background (x y : X) (p : X → X) (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    bit (background x y p) a b c d ↔
    ¬(marked x y a ∧ marked x y b) ∧ ¬(marked x y c ∧ marked x y d) := by
  rw [disjoint_edges _ ac ad bc bd]
  by_cases e : marked x y a ∧ marked x y b
  · simp [background, e.1, e.2, third e.1 e.2 ab ac bc, third e.1 e.2 ab ad bd]
  by_cases k : marked x y c ∧ marked x y d
  · simp [background, k.1, k.2, third k.1 k.2 cd ac.symm ad.symm,
      third k.1 k.2 cd bc.symm bd.symm]
  refine iff_of_true ?_ ⟨e, k⟩
  by_cases ma : marked x y a
  · have mb : ¬marked x y b := fun m => e ⟨ma, m⟩
    by_cases mc : marked x y c
    · have md : ¬marked x y d := fun m => k ⟨mc, m⟩
      simp [background, mb, md]
    simp [background, mb, mc]
  by_cases mc : marked x y c
  · have md : ¬marked x y d := fun m => k ⟨mc, m⟩
    simp [background, ma, md]
  simp [background, ma, mc]

private theorem common_end {z : X} (p q : X → X)
    (k : ¬∃ u, G.Adj u x ∧ G.Adj u y) (za : G.Adj z a) (zb : G.Adj z b) :
    bit (background x y p) z a z b ↔ bit (background x y q) z a z b := by
  rw [incident, incident]
  by_cases e : a = b
  · simp [e]
  have t : ¬(marked x y a ∧ marked x y b) := by
    rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact e rfl
    · exact k ⟨z, za, zb⟩
    · exact k ⟨z, zb, za⟩
    exact e rfl
  by_cases u : marked x y a
  · have v : ¬marked x y b := fun h => t ⟨u, h⟩
    simp [background, u, v]
  by_cases v : marked x y b <;> simp [background, u, v]

/-- On a pair without common neighbour the two marked labels may be joined or separated
without changing a single positivity bit. -/
theorem blind_bits (k : ¬∃ u, G.Adj u x ∧ G.Adj u y) (p q : X → X) :
    SameBits G (background x y p) (background x y q) := by
  intro a b c d ab cd
  by_cases ac : a = c
  · subst c
    exact common_end p q k ab cd
  by_cases ad : a = d
  · subst d
    rw [orient₂ _ a b c a, orient₂ (background x y q) a b c a]
    exact common_end p q k ab cd.symm
  by_cases bc : b = c
  · subst c
    rw [orient₁ _ a b b d, orient₁ (background x y q) a b b d]
    exact common_end p q k ab.symm cd
  by_cases bd : b = d
  · subst d
    rw [orient₁ _ a b c b, orient₁ (background x y q) a b c b,
      orient₂ _ b a c b, orient₂ (background x y q) b a c b]
    exact common_end p q k ab.symm cd.symm
  rw [disjoint_background x y p ab.ne cd.ne ac ad bc bd,
    disjoint_background x y q ab.ne cd.ne ac ad bc bd]

theorem bits_iff : BitsDetermine G ↔ Common G := by
  refine ⟨?_, fun k _ _ h => recover_bits k h⟩
  intro h x y ne
  by_contra k
  have e := read_eq_iff.mp (h _ _ (blind_bits k (fun _ => x) id)) x y
  simp [background, marked, ne] at e

end Obstruction

section Resolution

variable [Fintype X]

private theorem two_values (u : X → ℝ) (h : x ≠ y) :
    finiteSignedFiberMass u (merge {x, y}) none = u x + u y := by
  calc
    _ = ∑ z, ((if z = x then u z else 0) + (if z = y then u z else 0)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = x
      · simp [merge, hz, h]
      simp [merge, hz]
    _ = _ := by rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

private theorem two_bound {H : Set (X → ℝ)} (u v : H) (h : x ≠ y)
    (hu : 0 ≤ u.val y ∧ u.val y ≤ 1) (hv : 0 ≤ v.val y ∧ v.val y ≤ 1) :
    signature H {x, y} u v ≤ 1 := by
  unfold signature table finiteOverlapDefect
  rw [two_values _ h, two_values _ h, two_values _ h]
  unfold finiteProfileMeet
  have b := le_min hu.1 hv.1
  rcases le_total (u.val x) (v.val x) with k | k
  · rw [min_eq_left k]
    linarith only [b, hu.2, min_le_left (u.val x + u.val y) (v.val x + v.val y)]
  rw [min_eq_right k]
  linarith only [b, hv.2, min_le_right (u.val x + u.val y) (v.val x + v.val y)]

variable [DecidableEq X]

omit [Fintype X] in
private theorem unit_profile (h : a ≠ b) (y : X) :
    0 ≤ profile a b y ∧ profile a b y ≤ 1 := by
  unfold profile
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast count_le_one h y⟩

/-- At the closed half-unit radius, even using every edge fails. The all-half record fits
both an exact observer and any observer collapsing just one pair. -/
theorem half_unit [Nontrivial X] :
    ∃ f g : X → Option X, read f ≠ read g ∧ ∀ a b c d, a ≠ b → c ≠ d →
      |finiteOverlapDefectMass (profile a b) (profile c d) f - 1 / 2| ≤ 1 / 2 ∧
      |finiteOverlapDefectMass (profile a b) (profile c d) g - 1 / 2| ≤ 1 / 2 := by
  obtain ⟨x, y, n⟩ := Nontrivial.exists_pair_ne (α := X)
  refine ⟨merge {x, y}, some, ?_, ?_⟩
  · intro h
    have k : merge {x, y} x = merge {x, y} y := (merge_pair n).mpr (by simp)
    exact n (Option.some.inj ((read_eq_iff.mp h x y).mp k))
  intro a b c d p q
  constructor
  · let H : Set (X → ℝ) := Set.univ
    let A : H := ⟨profile a b, Set.mem_univ _⟩
    let B : H := ⟨profile c d, Set.mem_univ _⟩
    have lower : 0 ≤ finiteOverlapDefectMass (profile a b) (profile c d) (merge {x, y}) :=
      Finset.sum_nonneg fun _ _ => finiteOverlapDefect_nonneg _ _ _ _
    have upper : finiteOverlapDefectMass (profile a b) (profile c d) (merge {x, y}) ≤ 1 :=
      (regional_mass H {x, y} A B).le.trans
        (two_bound A B n (unit_profile p y) (unit_profile q y))
    rw [abs_sub_le_iff]
    constructor <;> linarith only [lower, upper]
  have z : finiteOverlapDefectMass (profile a b) (profile c d) some = 0 :=
    Finset.sum_eq_zero fun _ _ =>
      finiteOverlapDefect_eq_zero_of_injective _ _ (fun _ _ => Option.some.inj) _
  rw [z]
  norm_num

end Resolution

#print axioms half_unit
#print axioms recover_bits
#print axioms blind_bits
#print axioms bits_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges
