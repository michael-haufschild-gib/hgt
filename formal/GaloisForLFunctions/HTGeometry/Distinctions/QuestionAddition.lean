import GaloisForLFunctions.HTGeometry.Distinctions.OrderMaps

/-!
# The forced group law on first questions

An unnamed question is either silent or a first distinction. There
is a unique visible, symmetric, restriction-preserving law with two
inputs and one such output. Associativity, identity and cancellation
are consequences. Naming either side of a question is unnecessary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

structure Bit (X : Type*) where
  obs : Setoid X
  small : Narrow obs

namespace Bit
universe u
variable {X Y : Type*}

theorem ext {p q : Bit X} (k : ∀ x y, p.obs x y ↔ q.obs x y) : p = q := by
  have e : p.obs = q.obs := Setoid.ext k
  cases p
  cases q
  cases e
  rfl

def cut (S : Set X) : Bit X := ⟨questionOf S,narrow_question S⟩

theorem cut_eq (S T : Set X) : cut S = cut T ↔ S = T ∨ S = Tᶜ := by
  let e := Equiv.refl (Slot X)
  have u : cut S = cut T ↔ apart e (questionOf S) = apart e (questionOf T) :=
    ⟨fun g => congrArg (fun b : Bit X => apart e b.obs) g,fun g =>
      ext fun x y => by change questionOf S x y ↔ questionOf T x y; rw [apart_injective e g]⟩
  rw [u,apart_question,apart_question,front_eq]

theorem covers (p : Bit X) : ∃ S, cut S = p := by
  obtain ⟨S,k⟩ := narrow_iff.mp p.small
  exact ⟨S,ext fun x y => by change questionOf S x y ↔ _; rw [k]⟩

abbrev together (p q : Bit X) : Setoid X where
  r x y := p.obs x y ↔ q.obs x y
  iseqv := by
    refine ⟨fun x => iff_of_true (p.obs.refl _) (q.obs.refl _),fun {x y} i =>
      ⟨fun j => q.obs.symm (i.mp (p.obs.symm j)),fun j => p.obs.symm (i.mpr (q.obs.symm j))⟩,?_⟩
    intro x y z u v
    rw [Maps.narrow_triangle p.small y x z,Maps.narrow_triangle q.small y x z,v]
    have t : p.obs y x ↔ q.obs y x :=
      ⟨fun j => q.obs.symm (u.mp (p.obs.symm j)),fun j => p.obs.symm (u.mpr (q.obs.symm j))⟩
    rw [t]

theorem add_cut_obs (S T : Set X) : together (cut S) (cut T) = questionOf (toggle S T) := by
  apply Setoid.ext
  intro x y
  change (questionOf S x y ↔ questionOf T x y) ↔ _
  rw [asks,asks,asks,mem_toggle,mem_toggle]
  tauto

instance : Zero (Bit X) := ⟨⟨⊤,top_or_coatom.mp (.inl rfl)⟩⟩
instance : Neg (Bit X) := ⟨id⟩
instance : Add (Bit X) := ⟨fun p q => ⟨together p q,by
  obtain ⟨S,rfl⟩ := covers p
  obtain ⟨T,rfl⟩ := covers q
  rw [add_cut_obs]; exact narrow_question _⟩⟩

theorem add_at (p q : Bit X) (x y : X) :
    (p + q).obs x y ↔ (p.obs x y ↔ q.obs x y) := Iff.rfl

theorem zero_at (x y : X) : (0 : Bit X).obs x y := trivial

theorem zero_cut : cut (∅ : Set X) = 0 := ext fun _ _ => iff_of_true rfl trivial

theorem add_cut (S T : Set X) : cut S + cut T = cut (toggle S T) := by
  apply ext
  intro x y
  change together (cut S) (cut T) x y ↔ questionOf (toggle S T) x y
  rw [add_cut_obs]

theorem twice (p : Bit X) : p + p = 0 := by
  obtain ⟨S,rfl⟩ := covers p
  rw [add_cut,toggle_same,zero_cut]

instance : AddCommGroup (Bit X) where
  zero_add _ := ext fun x y => ⟨fun h => h.mp (zero_at x y),fun h => iff_of_true (zero_at x y) h⟩
  add_zero _ := ext fun x y => ⟨fun h => h.mpr (zero_at x y),fun h => iff_of_true h (zero_at x y)⟩
  add_comm p q := ext fun x y => iff_comm
  add_assoc p q r := by
    obtain ⟨S,rfl⟩ := covers p
    obtain ⟨T,rfl⟩ := covers q
    obtain ⟨U,rfl⟩ := covers r
    rw [add_cut,add_cut,add_cut,add_cut,toggle_assoc]
  neg_add_cancel := twice
  nsmul := nsmulRec
  zsmul := zsmulRec

def restrict (f : X → Y) : Bit Y →+ Bit X where
  toFun p := ⟨Setoid.comap f p.obs,(Maps.pullback f).2 p.obs p.small⟩
  map_zero' := ext fun _ _ => Iff.rfl
  map_add' _ _ := ext fun _ _ => Iff.rfl

theorem restrict_cut (f : X → Y) (S : Set Y) : restrict f (cut S) = cut (f ⁻¹' S) :=
  ext fun _ _ => Iff.rfl

theorem restrict_comp {Z : Type*} (f : X → Y) (g : Y → Z) (p : Bit Z) :
    restrict (g ∘ f) p = restrict f (restrict g p) := ext fun _ _ => Iff.rfl

theorem even_two (D : Set Two.{u}) :
    Even D.ncard ↔ ((⟨false⟩ : Two) ∈ D ↔ (⟨true⟩ : Two) ∈ D) := by
  let a : Two.{u} := ⟨false⟩
  let b : Two.{u} := ⟨true⟩
  have all (i : Two.{u}) : i = a ∨ i = b := by
    rcases i with ⟨_|_⟩
    · exact .inl rfl
    exact .inr rfl
  change _ ↔ (a ∈ D ↔ b ∈ D)
  have n : a ≠ b := fun h => Bool.false_ne_true (congrArg ULift.down h)
  by_cases u : a ∈ D <;> by_cases v : b ∈ D
  · have t : D = {a,b} := Set.ext fun i =>
      ⟨fun _ => all i,fun h => (Set.pair_subset_iff.mpr ⟨u,v⟩) h⟩
    rw [t,Set.ncard_pair n]
    exact iff_of_true ⟨1,rfl⟩ (iff_of_true (.inl rfl) (.inr rfl))
  · have t : D = {a} := Set.ext fun i => ⟨fun l => (all i).resolve_right
      (fun j => v (j ▸ l)),fun h => Set.singleton_subset_iff.mpr u h⟩
    rw [t,Set.ncard_singleton,Nat.even_iff]
    exact iff_of_false (by decide) (fun h => n.symm (h.mp rfl))
  · have t : D = {b} := Set.ext fun i => ⟨fun l => (all i).resolve_left
      (fun j => u (j ▸ l)),fun h => Set.singleton_subset_iff.mpr v h⟩
    rw [t,Set.ncard_singleton,Nat.even_iff]
    exact iff_of_false (by decide) (fun h => n (h.mpr rfl))
  have t : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i k =>
    (all i).elim (fun h => u (h ▸ k)) (fun h => v (h ▸ k))
  rw [t,Set.ncard_empty]
  exact iff_of_true ⟨0,rfl⟩ (iff_of_false (fun k => k.elim) (fun k => k.elim))

def pair {X : Type u} (p q : Bit X) : Family (Set.univ : Set Two.{u}) X :=
  ⟨fun i => if i.down then q.obs else p.obs,by
    rintro ⟨_|_⟩ _
    · exact p.small
    exact q.small⟩

theorem forced {F : Operation (Set.univ : Set Two.{u})} (h : Natural F) (a : Anonymous F)
    (k : Small F) (v : Visible F) {A : Type u} (p q : Bit A) :
    F A (pair p q) = (p + q).obs := by
  apply Setoid.ext
  intro x y
  rw [parity_decision h a k v,even_two,add_at]
  change (¬p.obs x y ↔ ¬q.obs x y) ↔ _
  tauto

#print axioms cut_eq
#print axioms add_at
#print axioms add_cut
#print axioms twice
#print axioms restrict
#print axioms restrict_comp
#print axioms even_two
#print axioms forced

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
