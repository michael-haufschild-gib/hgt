import GaloisForLFunctions.HTGeometry.Distinctions.First
import GaloisForLFunctions.HTGeometry.Distinctions.CutRecords

/-!
# Operations on observations without answer names

An observation is identified by the partition it induces. For an
arbitrary set of inputs, allow some to be silent or first. All other
inputs and the output may have arbitrarily many answers. A law commutes
with restriction along every map of sources. No comparison of two
sources is an input to the law.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I X Y Z : Type u} {B : Set I}

/-- At most two equivalence classes, without a choice of names. -/
def Narrow (r : Setoid X) : Prop := ∀ x y z, r x y ∨ r y z ∨ r x z

theorem narrow_ker {W : Type*} (f : X → W) :
    Narrow (Setoid.ker f) ↔ Silent f ∨ First f := by
  constructor
  · intro t
    by_cases k : Silent f
    · exact .inl k
    obtain ⟨x,y,n⟩ := detected.mp k
    refine .inr (first_iff.mpr ⟨x,y,n,fun z => ?_⟩)
    have a : f x = f y ∨ f y = f z ∨ f x = f z := t x y z
    exact (a.resolve_left n).elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  rintro (h|h) x y z
  · exact .inl (silent_iff.mp h x y)
  by_cases n : f x = f y
  · exact .inl n
  exact .inr ((h.covers n z).elim (fun e => .inr e.symm) (fun e => .inl e.symm))

theorem narrow_quotient (r : Setoid X) :
    Narrow r ↔ Silent (Quotient.mk r) ∨ First (Quotient.mk r) := by
  have k : Setoid.ker (Quotient.mk r) = r := Setoid.ext fun _ _ => Quotient.eq
  rw [← narrow_ker,k]

abbrev Family (B : Set I) (X : Type u) :=
  {v : I → Setoid X // ∀ i ∈ B, Narrow (v i)}

def pull (e : X → Y) (a : Family B Y) : Family B X :=
  ⟨fun i => Setoid.comap e (a.val i),fun i k x y z => a.property i k (e x) (e y) (e z)⟩

abbrev Operation (B : Set I) := ∀ X : Type u, Family B X → Setoid X

def Natural (F : Operation B) : Prop :=
  ∀ {X Y : Type u} (e : X → Y) (a : Family B Y),
    F X (pull e a) = Setoid.comap e (F Y a)

/-- Restriction to subobjects alone allows one extra operation. -/
def Restrictions (F : Operation B) : Prop :=
  ∀ {X Y : Type u} (e : X → Y), Function.Injective e → ∀ a : Family B Y,
    F X (pull e a) = Setoid.comap e (F Y a)

theorem Natural.restricts {F : Operation B} (h : Natural F) : Restrictions F :=
  fun e _ a => h e a

/-- Indices that tell two source points apart. -/
def diff (a : Family B X) (x y : X) := {i | ¬(a.val i) x y}

theorem diff_self (a : Family B X) (x : X) : diff a x x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun i k => k ((a.val i).refl x)

theorem diff_reverse (a : Family B X) (x y : X) : diff a y x = diff a x y :=
  Set.ext fun i => ⟨fun k w => k ((a.val i).symm w),fun k w => k ((a.val i).symm w)⟩

theorem diff_pull (a : Family B Y) (e : X → Y) (x y : X) :
    diff (pull e a) x y = diff a (e x) (e y) := rfl

def bits (B : Set I) (v : X → Set I) : Family B X :=
  ⟨fun i => Setoid.ker (fun x => i ∈ v x),by
    intro i _ x y z
    simp only [Setoid.ker_def,eq_iff_iff]
    tauto⟩

theorem diff_bits (B : Set I) (v : X → Set I) (x y : X) :
    diff (bits B v) x y = toggle (v x) (v y) := by
  ext i
  change (¬(i ∈ v x) = (i ∈ v y)) ↔ _
  rw [eq_iff_iff,mem_toggle]

abbrev Two := ULift.{u} Bool

def view (x y : X) (b : Two.{u}) := if b.down then y else x

theorem view_injective {x y : X} (n : x ≠ y) : Function.Injective (view x y) := by
  rintro ⟨a⟩ ⟨b⟩ k
  cases a <;> cases b
  · rfl
  · exact (n k).elim
  · exact (n k.symm).elim
  rfl

def test (B : Set I) (D : Set I) : Family B Two.{u} :=
  bits B (view ∅ D)

theorem diff_test (B : Set I) (D : Set I) :
    diff (test B D) ⟨false⟩ ⟨true⟩ = D := by
  rw [test,diff_bits]
  ext i
  simp [view,mem_toggle]

/-- On a source with two points the input family is determined by
the set of distinctions between them. -/
theorem calibrated (a : Family B Two.{u}) :
    a = test B (diff a ⟨false⟩ ⟨true⟩) := by
  set b := test B (diff a ⟨false⟩ ⟨true⟩)
  have w : diff a ⟨false⟩ ⟨true⟩ = diff b ⟨false⟩ ⟨true⟩ := (diff_test _ _).symm
  apply Subtype.ext
  funext i
  have t : a.val i ⟨false⟩ ⟨true⟩ ↔ b.val i ⟨false⟩ ⟨true⟩ :=
    not_iff_not.mp (Set.ext_iff.mp w i)
  apply Setoid.ext
  rintro ⟨x⟩ ⟨y⟩
  cases x <;> cases y
  · exact iff_of_true ((a.val i).refl _) ((b.val i).refl _)
  · exact t
  · exact ⟨fun h => (b.val i).symm (t.mp ((a.val i).symm h)),
      fun h => (a.val i).symm (t.mpr ((b.val i).symm h))⟩
  exact iff_of_true ((a.val i).refl _) ((b.val i).refl _)

def kernel (F : Operation B) : Set (Set I) :=
  {D | (F _ (test B D)) ⟨false⟩ ⟨true⟩}

variable {F : Operation B}

theorem by_view (a : Family B X) (x y : X)
    (e : F _ (pull (view x y) a) = Setoid.comap (view x y) (F X a)) :
    (F X a) x y ↔ diff a x y ∈ kernel F := by
  have k : pull (view x y) a = test B (diff a x y) := calibrated _
  rw [k] at e
  change (F X a) x y ↔ F _ (test B (diff a x y)) ⟨false⟩ ⟨true⟩
  rw [e]
  rfl

theorem Natural.formula (h : Natural F) (a : Family B X) (x y : X) :
    (F X a) x y ↔ diff a x y ∈ kernel F := by
  exact by_view a x y (h (view x y) a)

theorem Restrictions.formula (h : Restrictions F) (a : Family B X) (x y : X) (n : x ≠ y) :
    (F X a) x y ↔ diff a x y ∈ kernel F :=
  by_view a x y (h (view x y) (view_injective n) a)

theorem Natural.zero (h : Natural F) : ∅ ∈ kernel F := by
  let a := test B ∅
  have k := (h.formula a ⟨false⟩ ⟨false⟩).mp ((F _ a).refl _)
  rwa [diff_self] at k

theorem Natural.ext {G : Operation B} (h : Natural F) (k : Natural G)
    (w : kernel F = kernel G) : F = G := by
  funext X a
  apply Setoid.ext
  intro x y
  rw [h.formula,k.formula,w]

#print axioms narrow_ker
#print axioms narrow_quotient
#print axioms calibrated
#print axioms Natural.formula
#print axioms Restrictions.formula
#print axioms Natural.zero
#print axioms Natural.ext

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
