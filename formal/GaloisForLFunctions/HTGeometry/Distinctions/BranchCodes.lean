import GaloisForLFunctions.HTGeometry.Distinctions.HierarchyForest

/-!
# Uniform branching and all possible answer counts

A binary first choice followed by freely prescribable successive
symbols gives a hierarchy. The number of classes at each of its
vertices is one more than the number of symbols. Only finite
prefixes need to be prescribable.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

namespace Hierarchy

variable {X I : Type*} {b : X → Bool} {g : ℕ → X → I}

def prefixOrder (b : X → Bool) (g : ℕ → X → I) : ℕ → Setoid X
  | 0 => Setoid.ker b
  | n+1 => prefixOrder b g n ⊓ Setoid.ker (g n)

theorem zero_iff (x y : X) : prefixOrder b g 0 x y ↔ b x = b y := Iff.rfl

theorem next_iff (n : ℕ) (x y : X) :
    prefixOrder b g (n+1) x y ↔ prefixOrder b g n x y ∧ g n x = g n y := Iff.rfl

def Prescribes (b : X → Bool) (g : ℕ → X → I) :=
  Function.Surjective b ∧ ∀ n x i, ∃ y, prefixOrder b g n x y ∧ g n y = i

theorem Prescribes.splits [Nontrivial I] (h : Prescribes b g) : Splits (prefixOrder b g) := by
  obtain ⟨x,u⟩ := h.1 true
  obtain ⟨y,v⟩ := h.1 false
  refine ⟨visible.mpr ⟨x,y,?_⟩,?_,?_⟩
  · rw [zero_iff,u,v]; decide
  · intro a c d
    rw [zero_iff,zero_iff,zero_iff]
    cases b a <;> cases b c <;> cases b d <;> simp
  intro a
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨i,m⟩ := exists_ne (g n a)
  obtain ⟨c,k,l⟩ := h.2 n a i
  exact lt_of_le_not_ge (fun _ w => w.1) fun j => m (l.symm.trans (j k).2.symm)

/-- Reading the next symbol inside one prefix, with the exterior blank. -/
def symbol (b : X → Bool) (g : ℕ → X → I) (n : ℕ) (x y : X) : Option I :=
  if prefixOrder b g n x y then some (g n y) else none

theorem Prescribes.onto [Nontrivial I] (h : Prescribes b g) (n : ℕ) (x : X) :
    Function.Surjective (symbol b g n x) := by
  rintro (_|i)
  · obtain ⟨y,m⟩ := h.splits.beyond n x
    exact ⟨y,if_neg m⟩
  obtain ⟨y,k,l⟩ := h.2 n x i
  exact ⟨y,by rw [symbol,if_pos k,l]⟩

theorem Prescribes.vertex [Nontrivial I] (h : Prescribes b g) (n : ℕ) (x y z : X) :
    Hierarchy.vertex (prefixOrder b g) n x y z ↔ symbol b g n x y = symbol b g n x z := by
  change z ∈ cell (Hierarchy.vertex (prefixOrder b g) n x) y ↔ _
  simp only [symbol]
  by_cases i : prefixOrder b g n x y
  · rw [h.splits.inside i,if_pos i]
    change prefixOrder b g (n+1) y z ↔ _
    rw [next_iff]
    by_cases j : prefixOrder b g n x z
    · rw [if_pos j,Option.some.injEq,and_iff_right
        ((prefixOrder b g n).trans ((prefixOrder b g n).symm i) j)]
    rw [if_neg j]
    exact iff_of_false (fun k => j ((prefixOrder b g n).trans i k.1)) (fun t => nomatch t)
  rw [outside i,if_neg i]
  change ¬prefixOrder b g n x z ↔ _
  by_cases j : prefixOrder b g n x z
  · rw [if_pos j]; exact iff_of_false (fun k => k j) (fun t => nomatch t)
  rw [if_neg j]; exact iff_of_true j rfl

def answers {s : Setoid X} (f : X → I) (u : Function.Surjective f)
    (k : ∀ x y, s x y ↔ f x = f y) : Quotient s ≃ I :=
  let v : Quotient s → I := Quotient.lift f fun x y => (k x y).mp
  Equiv.ofBijective v ⟨fun a b => Quotient.inductionOn₂ a b fun x y j =>
    Quotient.sound ((k x y).mpr j),fun i => by
      obtain ⟨x,t⟩ := u i
      exact ⟨Quotient.mk _ x,t⟩⟩

theorem Prescribes.size [Nontrivial I] (h : Prescribes b g) {s : Setoid X}
    (i : s ∈ tree (prefixOrder b g)) : Nonempty (Quotient s ≃ Option I) := by
  obtain ⟨n,x,rfl⟩ := i
  exact ⟨answers _ (h.onto n x) (h.vertex n x)⟩

variable (a : X ≃ Bool × X) (e : X ≃ I × X)

def tail : ℕ → X → X
  | 0 => fun x => (a x).2
  | n+1 => fun x => (e (tail n x)).2

def output (n : ℕ) (x : X) := (e (tail a e n x)).1

def header (x : X) := (a x).1

theorem arbitrary_tail (n : ℕ) (x z : X) :
    ∃ y, prefixOrder (header a) (output a e) n x y ∧ tail a e n y = z := by
  induction n generalizing z with
  | zero =>
    refine ⟨a.symm (header a x,z),?_,?_⟩
    · rw [zero_iff,header,header,a.apply_symm_apply]
    simp only [tail,a.apply_symm_apply]
  | succ n ih =>
    obtain ⟨y,k,l⟩ := ih (e.symm (output a e n x,z))
    refine ⟨y,(next_iff _ _ _).mpr ⟨k,?_⟩,?_⟩
    · rw [output,output,l,e.apply_symm_apply]; rfl
    simp only [tail,l,e.apply_symm_apply]

theorem prescribes [Nonempty X] : Prescribes (header a) (output a e) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun i => ⟨a.symm (i,x),by rw [header,a.apply_symm_apply]⟩,?_⟩
  intro n z i
  obtain ⟨y,k,l⟩ := arbitrary_tail a e n z (e.symm (i,x))
  exact ⟨y,k,by rw [output,l,e.apply_symm_apply]⟩

#print axioms Prescribes.splits
#print axioms Prescribes.vertex
#print axioms Prescribes.size
#print axioms arbitrary_tail
#print axioms prescribes

end Hierarchy

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
