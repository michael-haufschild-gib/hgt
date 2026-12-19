import GaloisForLFunctions.HTGeometry.Distinctions.LosingTheFirstLevel

/-!
# Which sets tolerate a hidden distinction?

If two inputs with different answers are confused, a set
still has a definite image only if it misses both inputs
or has spare witnesses to both answers. This condition
suffices for the reading which merges only those inputs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

def Spare (g : X → Z) (A : Set X) (x : X) := ∃ y ∈ A, y ≠ x ∧ g y = g x

def Safe (g : X → Z) (A : Set X) (x y : X) :=
  (x ∉ A ∧ y ∉ A) ∨ (Spare g A x ∧ Spare g A y)

theorem Safe.flip (h : Safe g A x y) : Safe g A y x :=
  h.imp And.symm And.symm

theorem need_spare (h : Fixes (reportSet f) (reportSet g) A)
    (t : g x ≠ g y) (p : f x = f y) (l : x ∈ A) : Spare g A x ∧ Spare g A y := by
  obtain ⟨a,m,r,k⟩ := fixes_protects h _ l
  obtain ⟨b,q,s⟩ := fixes_excludes h _ l _ p
  refine ⟨⟨a,m,?_,r⟩,?_⟩
  · rintro rfl
    exact t (k _ p)
  obtain ⟨c,w,e,d⟩ := fixes_protects h _ q
  refine ⟨c,w,?_,e.trans s⟩
  rintro rfl
  exact t (d _ p.symm).symm

theorem safe_of_fixes (h : Fixes (reportSet f) (reportSet g) A)
    (t : g x ≠ g y) (p : f x = f y) : Safe g A x y := by
  by_cases l : x ∈ A
  · exact .inr (need_spare h t p l)
  by_cases m : y ∈ A
  · exact .inr (need_spare h t.symm p.symm m).symm
  exact .inl ⟨l,m⟩

theorem safe_iff (t : g x ≠ g y) :
    Fixes (reportSet (blur {x,y})) (reportSet g) A ↔ Safe g A x y := by
  refine ⟨fun h => safe_of_fixes h t (blur_merges _ _),fun h => fixes_iff.mpr ⟨?_,?_⟩⟩
  · intro a m
    by_cases p : a = x
    · subst a
      obtain ⟨z,r,q,l⟩ := (h.resolve_left fun b => b.1 m).1
      exact ⟨z,r,l,outside_pair q fun e => t (l.symm.trans (congrArg g e))⟩
    by_cases q : a = y
    · subst a
      obtain ⟨z,r,s,l⟩ := (h.resolve_left fun b => b.2 m).2
      exact ⟨z,r,l,outside_pair (fun e => t ((congrArg g e).symm.trans l)) s⟩
    exact ⟨a,m,rfl,outside_pair p q⟩
  intro a m b l
  rcases blur_eq.mp l with rfl|⟨s,q⟩
  · exact ⟨_,m,rfl⟩
  have z := h.resolve_left fun n => by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at s
    rcases s with rfl|rfl
    · exact n.1 m
    exact n.2 m
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
  rcases q with rfl|rfl
  · obtain ⟨c,r,_,p⟩ := z.1
    exact ⟨c,r,p⟩
  obtain ⟨c,r,_,p⟩ := z.2
  exact ⟨c,r,p⟩

theorem not_safe (h : x ∈ A) (l : ¬Spare g A x) : ¬Safe g A x y :=
  fun s => s.elim (fun u => u.1 h) fun u => l u.1

theorem absent (h : g x ∉ reportSet g A) : ¬Spare g A x :=
  fun ⟨y,s,_,e⟩ => h ⟨y,s,e⟩

#print axioms Safe.flip
#print axioms need_spare
#print axioms safe_of_fixes
#print axioms safe_iff
#print axioms not_safe
#print axioms absent

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
