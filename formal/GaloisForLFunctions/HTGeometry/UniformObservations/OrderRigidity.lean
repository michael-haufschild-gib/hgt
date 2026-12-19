import GaloisForLFunctions.HTGeometry.UniformObservations.Filters

/-!
# Exactly two possible orders

The filters of a candidate rule furnish a presentation of the same
exclusion data as the row and column filters. Connectivity fixes them
up to one global exchange. Filtering the polarized response now recovers
the entire ordered rule. Associativity is a conclusion.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order

universe u
variable {X Y : Type u} {T U : Law X Y}

def matchings (X Y : Type u) : Set (Set (X × Y)) :=
  {s | Set.InjOn Prod.fst s ∧ Set.InjOn Prod.snd s}

theorem touches (a b : X × Y) :
    Touch (matchings X Y) a b ↔ a.1 = b.1 ∨ a.2 = b.2 := by
  have p : Presents (matchings X Y) Prod.fst Prod.snd :=
    ⟨fun _ _ h => h, fun _ => Iff.rfl⟩
  exact p.touch a b

theorem connected (X Y : Type u) : Connected (matchings X Y) := by
  intro a b
  let p := (a.1, b.2)
  exact (Relation.ReflTransGen.single ((touches a p).mpr (.inl rfl))).tail
    ((touches p b).mpr (.inr rfl))

private theorem detects {A B V : Space X Y} (ne : V ≠ 0)
    (a : A = V ∨ A = 0) (b : B = V ∨ B = 0) :
    A+B ≠ 0 ↔ A = V ∨ B = V := by
  have d : V+V ≠ 0 := by
    rw [← two_smul ℂ, Ne, smul_eq_zero]
    exact fun h => h.elim two_ne_zero ne
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp only [d, ne, Ne.symm ne, zero_add, add_zero, ne_eq, not_true_eq_false,
      not_false_eq_true, or_true, true_or, or_self]

variable [Fintype X] [Fintype Y]

namespace Fits

variable (h : Fits T)

def kept (h : Fits T) : Setoid (X × Y) where
  r a b := left T a (site b) = site b
  iseqv := ⟨h.fix, fun k => h.reciprocal _ _ k, fun k p => h.transfer _ _ _ k p⟩

theorem support (h : Fits T) (a b : X × Y) :
    Touch (matchings X Y) a b ↔
      left T a (site b) = site b ∨ right T a (site b) = site b := by
  have r : right T a (site b) = site b ∨ right T a (site b) = 0 := h.reversed.select a b
  rw [← detects (site_ne b) (h.select a b) r, h.sum a, left_site, right_site, touches]
  have d : site b + site b ≠ 0 :=
    (detects (site_ne b) (.inl rfl) (.inl rfl)).mpr (.inl rfl)
  by_cases p : a.1 = b.1 <;> by_cases q : a.2 = b.2 <;>
    simp only [p, q, if_true, if_false, zero_add, add_zero, d, site_ne,
      ne_eq, not_true_eq_false, not_false_eq_true, true_or, false_or, or_true]

theorem separate (h : Fits T) {a b : X × Y}
    (l : left T a (site b) = site b) (r : right T a (site b) = site b) : a = b := by
  have e := isolates a (site b) (by rw [← h.sum, l, r])
  by_contra ne
  have z : site b a.1 a.2 = 0 := by
    rw [site, atom, single_apply, if_neg (fun d => ne (Prod.ext d.1 d.2).symm)]
  rw [z, zero_smul] at e
  exact site_ne b e

def roles (h : Fits T) : Roles (matchings X Y) where
  left := h.kept
  right := h.reversed.kept
  cover := h.support
  separate _ _ := h.separate

theorem reverse_roles (h : Fits T) : h.reversed.roles = h.roles.swap := rfl

/-- On the full space a filter is fixed by the equivalence class it retains. -/
theorem left_equal (h : Fits T) (g : Fits U) (e : h.kept = g.kept)
    (a : X × Y) (A : Space X Y) : left T a A = left U a A := by
  refine Order.extend (P := fun B => left T a B = left U a B) ?_
    (fun B C u v => (h.1.addR _ _ _ _).trans
      ((congrArg₂ (· + ·) u v).trans (g.1.addR _ _ _ _).symm))
    (fun z B u => (h.1.scaleR z _ _ _).trans
      ((congrArg (z • ·) u).trans (g.1.scaleR z _ _ _).symm))
    ((h.1.zeroR _ _).trans (g.1.zeroR _ _).symm) A
  intro b
  by_cases k : h.kept a b
  · have k' : g.kept a b := e ▸ k
    exact Eq.trans (show left T a (site b) = site b from k)
      (show left U a (site b) = site b from k').symm
  have k' : ¬ g.kept a b := e ▸ k
  exact ((h.select a b).resolve_left k).trans ((g.select a b).resolve_left k').symm

/-- Filtering the symmetric sum extracts one order if the other outer
site is rejected at that end. -/
theorem extract_left (h : Fits T) {a c : X × Y} (z : left T a (site c) = 0)
    (B : Space X Y) :
    left T a (sym T (site a) B (site c)) = T (site a) B (site c) := by
  rw [sym, show ∀ M N, left T a (M+N) = left T a M + left T a N from h.1.addR _ _,
    (h.2.1 _ _ _ _).1, (h.2.1 _ _ _ _).1, h.fix, z, h.1.zeroL, add_zero]

theorem extract_right (h : Fits T) {a c : X × Y} (z : right T c (site a) = 0)
    (B : Space X Y) :
    right T c (sym T (site a) B (site c)) = T (site a) B (site c) := by
  rw [sym, show ∀ M N, right T c (M+N) = right T c M + right T c N from
    fun M N => h.1.addL M N _ _, (h.2.1 _ _ _ _).2, (h.2.1 _ _ _ _).2,
    show right T c (site c) = site c from h.fix c, z, h.1.zeroR, add_zero]

theorem determined (h : Fits T) (g : Fits U) (e : h.roles = g.roles) : T = U := by
  have symm := (h.2.2.symmetric_part h.1).trans (g.2.2.symmetric_part g.1).symm
  have l := h.left_equal g (congrArg Roles.left e)
  have r (a A) : right T a A = right U a A :=
    h.reversed.left_equal g.reversed (congrArg Roles.right e) a A
  apply h.1.ext g.1
  intro a b c
  rcases h.select a c with p|p
  · rcases h.reversed.select c a with q|q
    · have ac : a = c := h.separate p (h.reversed.reciprocal c a q)
      subst c
      have eq := congrFun (congrFun (congrFun symm (site a)) (site b)) (site a)
      apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
      simpa only [two_smul, sym] using eq
    · have z : right T c (site a) = 0 := q
      have z' := (r c (site a)).symm.trans z
      rw [← h.extract_right z, ← g.extract_right z', symm, r]
  · have p' := (l a (site c)).symm.trans p
    rw [← h.extract_left p, ← g.extract_left p', symm, l]

theorem dichotomy (h : Fits T) (g : Fits U) : T = U ∨ T = rev U := by
  rcases h.roles.unique (connected X Y) g.roles with e|e
  · exact .inl (h.determined g e)
  · exact .inr (h.determined g.reversed (e.trans g.reverse_roles.symm))

end Fits

/-- No identity, multiplication table or associativity is included in the tests. -/
theorem classification (T : Law X Y) : Fits T ↔ T = triple ∨ T = rev triple := by
  refine ⟨fun h => h.dichotomy fits_triple, ?_⟩
  rintro (rfl|rfl)
  · exact fits_triple
  · exact fits_triple.reversed

theorem Fits.associative (h : Fits T) (A B C D F : Space X Y) :
    T (T A B C) D F = T A B (T C D F) ∧ T (T A B C) D F = T A (T D C B) F := by
  rcases (classification T).mp h with rfl|rfl <;>
    simp only [rev, triple, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, and_self]

#print axioms Fits.separate
#print axioms Fits.determined
#print axioms classification
#print axioms Fits.associative

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order
