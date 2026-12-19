import GaloisForLFunctions.HTGeometry.Distinctions.OneBitPerSample

/-!
# Every indispensable cut has a visible side

An answer class is compulsory precisely when it or
its complement is a maximal marked sample. Thus a
minimal explanation, when one exists, is least and
has no choices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}


def essential (M : Set (Set X)) :=
  {A | ∀ H, Explains M H → A ∈ H}

def erase (A : Set X) (H : Set (Set X)) := {B | B ∈ H ∧ B ≠ A ∧ B ≠ Aᶜ}

def Irredundant (M H : Set (Set X)) :=
  Explains M H ∧ ∀ N, Explains M N → N ⊆ H → H ⊆ N

theorem Paired.erase (t : Paired H) (A : Set X) : Paired (erase A H) := by
  rintro B ⟨u,p,k⟩
  refine ⟨t u,fun e => k ?_,fun e => p ?_⟩
  · rw [← e,compl_compl]
  rw [← compl_compl B,e,compl_compl]

theorem Explains.strict (h : Explains M H) (t : A ∉ frontier M)
    (m : A ∈ H) : ∃ B ∈ H, A ⊆ B ∧ B ≠ A := by
  by_contra z
  apply t
  refine ⟨h.sub m,fun B b c => ?_⟩
  obtain ⟨D,d,v⟩ := show B ∈ below H from h.2.le b
  have e : D = A := by_contra fun n => z ⟨D,d,c.trans v,n⟩
  exact Set.Subset.antisymm (v.trans e.le) c

theorem Explains.remains (h : Explains M H) (p : A ∉ frontier M)
    (q : Aᶜ ∉ frontier M) (m : A ∈ H) : A ∈ below (erase A H) := by
  obtain ⟨B,t,u,n⟩ := h.strict p m
  by_cases e : B = Aᶜ
  · obtain ⟨C,d,v,w⟩ := h.strict q (h.1 m)
    have g := (u.trans e.le).trans v
    have k : C ≠ A := fun z => w (Set.Subset.antisymm
      (z.le.trans (u.trans e.le)) v)
    exact ⟨C,⟨d,k,w⟩,g⟩
  exact ⟨B,⟨t,n,e⟩,u⟩

theorem Explains.remove (h : Explains M H) (n : A ∉ forced M) :
    Explains M (erase A H) := by
  have p : A ∉ frontier M := fun t => n (.inl t)
  have q : Aᶜ ∉ frontier M := fun t => n (.inr t)
  refine ⟨h.1.erase _,Set.Subset.antisymm ?_ ((below_mono
    (show erase A H ⊆ H from fun _ t => t.1)).trans h.2.ge)⟩
  intro S t
  obtain ⟨B,u,v⟩ := show S ∈ below H from h.2.le t
  apply below_down _ _ v
  by_cases e : B = A
  · subst B
    exact h.remains p q u
  by_cases f : B = Aᶜ
  · subst B
    obtain ⟨C,⟨d,b,c⟩,l⟩ := h.remains q (by rw [compl_compl]; exact p) u
    rw [compl_compl] at c
    exact ⟨C,⟨d,c,b⟩,l⟩
  exact ⟨B,⟨u,e,f⟩,Set.Subset.rfl⟩

theorem indispensable (t : ∃ H, Explains M H) : essential M = forced M := by
  obtain ⟨H,h⟩ := t
  refine Set.Subset.antisymm (fun A k => by_contra fun n => ?_)
    (fun _ m _ p => p.lower m)
  exact (k _ (h.remove n)).2.1 rfl

theorem irredundant : Irredundant M H ↔ Explains M H ∧ H = forced M := by
  refine ⟨fun t => ⟨t.1,Set.Subset.antisymm ?_ t.1.lower⟩,fun t => ⟨t.1,?_⟩⟩
  · intro A m
    by_contra n
    exact (t.2 _ (t.1.remove n) (fun _ k => k.1) m).2.1 rfl
  exact fun _ h _ => t.2.le.trans h.lower

theorem least :
    (∃ H, Irredundant M H) ↔ M = below (forced M) := by
  constructor
  · rintro ⟨H,t⟩
    rw [irredundant] at t
    exact t.2 ▸ t.1.2
  exact fun k => ⟨_,irredundant.mpr ⟨⟨paired_forced _,k⟩,rfl⟩⟩


#print axioms Paired.erase
#print axioms Explains.strict
#print axioms Explains.remains
#print axioms Explains.remove
#print axioms indispensable
#print axioms irredundant
#print axioms least

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
