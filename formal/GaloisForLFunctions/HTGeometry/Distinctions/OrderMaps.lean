import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfCuts
import GaloisForLFunctions.HTGeometry.Distinctions.FourLaws

/-!
# Maps of observation orders

A map of orders preserves simultaneous experiments, including the
empty experiment, and carries a silent or first observation to one
of the same two kinds. At output resolution at most two, these maps
are precisely single threshold tests. In general every comparison
has its own threshold and the first observations determine it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y Z : Type*} {F : Setoid Y → Setoid X}

def Simultaneous (F : Setoid Y → Setoid X) : Prop :=
  ∀ (A : Set (Setoid Y)) x y, F (sInf A) x y ↔ ∀ r ∈ A, F r x y

def Lawful (F : Setoid Y → Setoid X) : Prop :=
  Simultaneous F ∧ ∀ r, Narrow r → Narrow (F r)

theorem pullback (f : X → Y) : Lawful (Setoid.comap f) :=
  ⟨fun _ _ _ => Setoid.sInf_iff,fun _ h x y z => h (f x) (f y) (f z)⟩

theorem Lawful.comp {G : Setoid Z → Setoid Y} (h : Lawful F) (k : Lawful G) :
    Lawful (F ∘ G) := by
  refine ⟨fun A x y => ?_,fun _ a => h.2 _ (k.2 _ a)⟩
  have w : G (sInf A) = sInf (G '' A) := by
    apply Setoid.ext
    intro i j
    rw [k.1,Setoid.sInf_iff]
    exact ⟨by rintro v _ ⟨r,u,rfl⟩; exact v r u,fun v r u => v _ ⟨_,u,rfl⟩⟩
  rw [Function.comp_apply,w,h.1]
  exact ⟨by rintro v r u; exact v _ ⟨r,u,rfl⟩,by rintro v _ ⟨r,u,rfl⟩; exact v r u⟩

theorem iso (f : Setoid Y ≃o Setoid X) : Lawful f := by
  constructor
  · intro A x y
    have k : f (sInf A) = sInf (f '' A) := by
      apply le_antisymm
      · apply le_sInf
        rintro _ ⟨r,i,rfl⟩
        exact f.le_iff_le.mpr (sInf_le i)
      apply f.symm_apply_le.mp
      exact le_sInf fun _ i => f.symm_apply_le.mpr (sInf_le ⟨_,i,rfl⟩)
    rw [k,Setoid.sInf_iff]
    exact ⟨fun v r u => v _ ⟨_,u,rfl⟩,by rintro v _ ⟨r,u,rfl⟩; exact v r u⟩
  intro r n
  rw [← top_or_coatom] at n ⊢
  rcases n with rfl|i
  · exact .inl f.map_top
  exact .inr ((f.isCoatom_iff _).mpr i)

@[implicit_reducible] def threshold (F : Setoid Y → Setoid X) (x y : X) := sInf {r | F r x y}

namespace Simultaneous
variable (h : Simultaneous F)
include h

theorem monotone : Monotone F := by
  intro s t l
  apply Setoid.le_def.mpr
  intro x y k
  have e : sInf {s,t} = s := by rw [sInf_pair,inf_eq_left.mpr l]
  exact (h {s,t} x y).mp (e.symm ▸ k) t (.inr rfl)

theorem comparison (r : Setoid Y) (x y : X) : F r x y ↔ threshold F x y ≤ r := by
  refine ⟨fun i => sInf_le (show r ∈ {s | F s x y} from i),fun i => ?_⟩
  exact h.monotone i ((h _ _ _).mpr fun _ k => k)

theorem cuts_determine (r : Setoid Y) (x y : X) :
    F r x y ↔ ∀ S, r ≤ questionOf S → F (questionOf S) x y := by
  refine ⟨fun i _ k => h.monotone k i,fun k => (h.comparison _ _ _).mpr ?_⟩
  apply coatoms_detect.mp (coatomistic Y)
  intro q n l
  obtain ⟨S,rfl⟩ := narrow_iff.mp (coatom_iff.mp n).2
  exact (h.comparison _ _ _).mp (k S l)

theorem ext {G : Setoid Y → Setoid X} (k : Simultaneous G)
    (w : ∀ S, F (questionOf S) = G (questionOf S)) : F = G := by
  funext r
  apply Setoid.ext
  intro x y
  rw [h.cuts_determine,k.cuts_determine]
  exact forall_congr' fun S => by rw [w S]

end Simultaneous

/-- A single resolution step. -/
abbrev step (p : Setoid Y) (q : Setoid X) (r : Setoid Y) : Setoid X :=
  if p ≤ r then ⊤ else q

theorem step_at (p : Setoid Y) (q : Setoid X) (r : Setoid Y) (x y : X) :
    step p q r x y ↔ p ≤ r ∨ q x y := by
  by_cases k : p ≤ r
  · rw [step,if_pos k]; exact iff_of_true trivial (.inl k)
  rw [step,if_neg k,or_iff_right k]

theorem lawful_step (p : Setoid Y) {q : Setoid X} (k : Narrow q) :
    Lawful (step p q) := by
  constructor
  · intro A x y
    rw [step_at,le_sInf_iff]
    constructor
    · rintro (h|h) r i
      · exact (step_at _ _ _ _ _).mpr (.inl (h _ i))
      exact (step_at _ _ _ _ _).mpr (.inr h)
    intro w
    by_cases i : q x y
    · exact .inr i
    exact .inl fun r u => ((step_at _ _ _ _ _).mp (w _ u)).resolve_right i
  intro r _
  by_cases i : p ≤ r
  · rw [step,if_pos i]; exact fun _ _ _ => .inl trivial
  rwa [step,if_neg i]

theorem low (h : Simultaneous F) (k : Narrow (F ⊥)) :
    ∃ p : Setoid Y, F = step p (F ⊥) := by
  have b (r) : F ⊥ ≤ F r := h.monotone bot_le
  by_cases z : F ⊥ = ⊤
  · refine ⟨⊥,funext fun r => ?_⟩
    have v := b r
    rw [z] at v
    rw [step,if_pos bot_le,top_le_iff.mp v]
  obtain ⟨x,y,n⟩ := visible.mp z
  refine ⟨threshold F x y,funext fun r => ?_⟩
  by_cases l : threshold F x y ≤ r
  · rw [step,if_pos l]
    exact by_contra fun u => n (by rw [← proper_above k (b r) u]; exact (h.comparison _ _ _).mpr l)
  rw [step,if_neg l]
  exact proper_above k (b r) fun g => l ((h.comparison _ _ _).mp (silent_iff_top.mp g _ _))

theorem three_classes {r : Setoid X} (k : ¬Narrow r) {x y : X} (_n : ¬r x y) :
    ∃ z, ¬r x z ∧ ¬r y z := by
  by_contra p
  have w (z : X) : r z x ∨ r z y :=
    or_iff_not_imp_left.mpr fun u => by_contra fun v =>
      p ⟨z,fun t => u (r.symm t),fun t => v (r.symm t)⟩
  apply k
  intro a b c
  rcases w a with i|i <;> rcases w b with j|j <;> rcases w c with l|l <;>
    first | exact .inl (r.trans i (r.symm j)) | exact .inr (.inl (r.trans j (r.symm l))) |
      exact .inr (.inr (r.trans i (r.symm l)))

theorem narrow_triangle {r : Setoid X} (t : Narrow r) (x y z : X) :
    r y z ↔ (r x y ↔ r x z) := by
  refine ⟨fun k => ⟨fun a => r.trans a k,fun b => r.trans b (r.symm k)⟩,fun e => ?_⟩
  rcases t x y z with i|j|k
  · exact r.trans (r.symm i) (e.mp i)
  · exact j
  exact r.trans (r.symm (e.mpr k)) k

#print axioms pullback
#print axioms Lawful.comp
#print axioms iso
#print axioms Simultaneous.comparison
#print axioms Simultaneous.cuts_determine
#print axioms Simultaneous.ext
#print axioms lawful_step
#print axioms low
#print axioms three_classes
#print axioms narrow_triangle

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
