import GaloisForLFunctions.HTGeometry.UniformObservations.Cuts
import GaloisForLFunctions.HTGeometry.UniformObservations.Intersections

/-!
# When prescribed coordinates extend to a simultaneous family

Two tests may give a perfect Cartesian labelling on their own. They
extend together, with these same labels, to a system representing every
anonymous observation and every possible refinement exactly when their
cell widths are coprime.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X Y : Type*} {R S : Setoid X}

/-- Preserve the actual labelled tests, including which points they identify. -/
def Coexist (R S : Setoid X) : Prop :=
  ∃ C, Simultaneous C ∧ R ∈ C ∧ S ∈ C

variable [Fintype X] [Nonempty X] {T : Table X} {i j : ℕ}

theorem Optimal.rename (h : Optimal T) (e : Equiv.Perm X) :
    Optimal (fun n => Setoid.comap e (T n)) := by
  apply (optimal_iff _).mpr
  intro i j hi hj x
  refine Eq.trans ?_ (h.meet hi hj (e x))
  apply card_equiv e
  intro y
  simp only [mem_cell, Setoid.inf_iff_and, Setoid.comap_rel]

theorem Coexist.joint (p : Coexist R S) (a : Uniform R i) (b : Uniform S j) :
    Uniform (R ⊓ S) (i.gcd j) := by
  obtain ⟨C,c,r,s⟩ := p
  obtain ⟨T,h,rfl⟩ := ((simultaneous_iff _).mp c).table
  obtain ⟨u,hu,rfl⟩ := r
  obtain ⟨v,hv,rfl⟩ := s
  let x := Classical.arbitrary X
  rw [← a x, ← b x, hu x, hv x]
  exact h.meet hu.dvd_card hv.dvd_card

private theorem size_of_coordinates (a : Uniform R i) (b : Uniform S j)
    (bij : Function.Bijective (coordinates R S)) : i*j = Fintype.card X := by
  have e := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_prod] at e
  haveI : Nonempty (Quotient S) := ⟨Quotient.mk S (Classical.arbitrary X)⟩
  have eq : Fintype.card (Quotient R) = j :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos (e.symm.trans b.card_quotient)
  rw [← eq]
  exact a.card_quotient.symm

/-- Sufficiency uses a single permutation aligning both prescribed quotient maps. -/
theorem coexist_iff (a : Uniform R i) (b : Uniform S j)
    (bij : Function.Bijective (coordinates R S)) : Coexist R S ↔ i.Coprime j := by
  constructor
  · intro p
    have eq : R ⊓ S = ⊥ :=
      le_bot_iff.mp (Setoid.le_def.mpr fun h => bij.1 (coordinates_eq.mpr h))
    have u := p.joint a b
    rw [eq] at u
    let x := Classical.arbitrary X
    exact (u x).symm.trans (uniform_bot X x)
  · intro cop
    obtain ⟨T,h⟩ := optimal_exists X
    have u := h.uniform a.dvd_card
    have v := h.uniform b.dvd_card
    have star := (h.cartesian_iff a.dvd_card b.dvd_card).mpr ⟨cop,size_of_coordinates a b bij⟩
    let p := Equiv.ofBijective _ bij
    let q := Equiv.ofBijective _ star
    let l : Quotient R ≃ Quotient (T i) :=
      Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left a.pos
        (a.card_quotient.symm.trans u.card_quotient))
    let r : Quotient S ≃ Quotient (T j) :=
      Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left b.pos
        (b.card_quotient.symm.trans v.card_quotient))
    let e : Equiv.Perm X := p.trans ((l.prodCongr r).trans q.symm)
    have same (x : X) : coordinates (T i) (T j) (e x) = (l.prodCongr r) (coordinates R S x) :=
      q.apply_symm_apply _
    have le (x : X) : Quotient.mk (T i) (e x) = l (Quotient.mk R x) := congrArg Prod.fst (same x)
    have re (x : X) : Quotient.mk (T j) (e x) = r (Quotient.mk S x) := congrArg Prod.snd (same x)
    let U : Table X := fun n => Setoid.comap e (T n)
    have opt : Optimal U := h.rename e
    refine ⟨readings U,(simultaneous_iff _).mpr opt.complete,
      ⟨i,opt.uniform a.dvd_card,?_⟩,⟨j,opt.uniform b.dvd_card,?_⟩⟩
    · apply Setoid.ext
      intro x y
      rw [show U i x y ↔ T i (e x) (e y) from Iff.rfl, ← Quotient.eq, le, le,
        l.injective.eq_iff, Quotient.eq]
    · apply Setoid.ext
      intro x y
      rw [show U j x y ↔ T j (e x) (e y) from Iff.rfl, ← Quotient.eq, re, re,
        r.injective.eq_iff, Quotient.eq]

variable [Fintype Y] [Nonempty Y]

/-- The two coordinates of the completed rectangle. -/
def JointCoordinates (X Y : Type*) : Prop :=
  Coexist (Setoid.ker (Prod.fst : X × Y → X)) (Setoid.ker Prod.snd)

theorem jointCoordinates_iff (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    JointCoordinates X Y ↔ (Fintype.card X).Coprime (Fintype.card Y) := by
  have a : Uniform (Setoid.ker (Prod.fst : X × Y → X)) (Fintype.card Y) :=
    uniform_coordinate (Equiv.refl _)
  have b : Uniform (Setoid.ker (Prod.snd : X × Y → Y)) (Fintype.card X) :=
    uniform_coordinate (Equiv.prodComm _ _)
  rw [JointCoordinates, Nat.coprime_comm]
  apply coexist_iff a b
  constructor
  · intro p q eq
    have h := coordinates_eq.mp eq
    exact Prod.ext h.1 h.2
  · rintro ⟨l,r⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective l
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective r
    exact ⟨(x.1,y.2), Prod.ext (Quotient.sound rfl) (Quotient.sound rfl)⟩

#print axioms Coexist.joint
#print axioms coexist_iff
#print axioms jointCoordinates_iff

end GaloisForLFunctions.HTGeometry.UniformObservations
