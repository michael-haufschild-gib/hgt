import GaloisForLFunctions.HTGeometry.Distinctions.LanguageIsomorphisms

/-!
# Full reconstruction of statements and dynamics

Once there is a divisible proper statement, the order of
losses remembers the entire original algebra. Every isomorphism
of such orders comes from a unique isomorphism of statements.
The same isomorphism conjugates the whole action of reversals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

variable {i : Loss B ≃o Loss C} {e f : B ≃o C}

theorem extend_unique (h : Ample B) (t : ∀ x, Wide x → e x = f x) : e = f := by
  apply OrderIso.ext
  funext x
  by_cases k : x = ⊥
  · rw [k,e.map_bot,f.map_bot]
  by_cases a : IsAtom x
  · have g := t _ (h.other a)
    rw [map_not,map_not] at g
    exact compl_injective g
  exact t x ⟨k,a⟩

theorem Transports.unique (h : Ample B) (a : Transports i e) (b : Transports i f) : e = f :=
  extend_unique h fun x k => Wide.identity ((map_wide e).mpr k) ((map_wide f).mpr k)
    ((a x).symm.trans (b x))

theorem reconstruction (h : Ample B) (i : Loss B ≃o Loss C) :
    ∃! e : B ≃o C, liftOrder e = i := by
  have k := recover_forget h i
  refine ⟨_,only_transport k,fun e t => Transports.unique h ?_ k⟩
  rw [← t]
  exact lifted e

def allIsomorphisms (h : Ample B) : (B ≃o C) ≃ (Loss B ≃o Loss C) where
  toFun := liftOrder
  invFun := recover h
  left_inv e := Transports.unique h (recover_forget h _) (lifted e)
  right_inv i := only_transport (recover_forget h i)

theorem natural_reversal (h : Ample B) (i : Loss B ≃o Loss C) (u : Loss B) :
    (i u).turn ∘ recover h i = recover h i ∘ u.turn :=
  funext ((recover_forget h i).turn u)

theorem commute_conjugate (h : Ample B) (i : Loss B ≃o Loss C) {p q : B → B} {r s : C → C}
    (a : r ∘ recover h i = recover h i ∘ p) (b : s ∘ recover h i = recover h i ∘ q) :
    r ∘ s = s ∘ r ↔ p ∘ q = q ∘ p := by
  let e := recover h i
  have m (x) : r (e x) = e (p x) := congrFun a x
  have n (x) : s (e x) = e (q x) := congrFun b x
  constructor
  · intro t
    funext x
    apply e.injective
    have k := congrFun t (e x)
    simpa only [Function.comp_apply,m,n] using k
  intro t
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Function.comp_apply,m,n]
  exact congrArg e (congrFun t x)

def execute : List (Loss B) → B → B
  | [], x => x
  | u :: l, x => execute l (u.turn x)

theorem all_words (h : Ample B) (i : Loss B ≃o Loss C) (l : List (Loss B)) (x : B) :
    execute (l.map i) (recover h i x) = recover h i (execute l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons,execute,execute,(recover_forget h i).turn,ih]

theorem same_words (h : Ample B) (i : Loss B ≃o Loss C) (l r : List (Loss B)) :
    execute (l.map i) = execute (r.map i) ↔ execute l = execute r := by
  constructor
  · intro e
    funext x
    apply (recover h i).injective
    rw [← all_words,← all_words,e]
  intro e
  funext y
  obtain ⟨x,rfl⟩ := (recover h i).surjective y
  rw [all_words,all_words,e]

#print axioms all_words
#print axioms same_words
#print axioms extend_unique
#print axioms Transports.unique
#print axioms reconstruction
#print axioms allIsomorphisms
#print axioms natural_reversal
#print axioms commute_conjugate

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
