import GaloisForLFunctions.HTGeometry.UniformObservations.MinimumGeometry

/-!
# The exact threshold for minimum size to force composition

A wedge with side sizes A and B has minimum extension size AB under
the two common-neighbour tests. Every minimum extension admits the
binary law exactly when the shorter side has at most two alternatives.
The first ambiguity has five observed points and nine completed points.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Cross

open LocalTests
open scoped Classical

variable {a b : ℕ} {F : Type*} {M : Set (Set F)} {f : Points a b → F}

/-- With at most one noncentral alternative on a side, any two
added points must exclude each other. Otherwise they need a second
common neighbour which does not exist at the minimum. -/
theorem thin [Fintype F] (h : Faithful (wedge a b) M f) (d : NoDiamond M)
    (sq : Squares M) (size : Fintype.card F = (a+1)*(b+1)) (small : a ≤ 1 ∨ b ≤ 1)
    {i k : Fin a} {j l : Fin b} {z w} (u : New M f i j z) (v : New M f k l w) :
    Touch M z w := by
  by_contra n
  have disagree {r s} (p : New M f r s z) (q : New M f r s w) : False :=
    n (.inl (((equality h d sq size).1 r s).unique p q))
  have unique {m : ℕ} (e : m ≤ 1) (x y : Fin m) : x = y := by
    apply Fin.ext
    omega
  rcases small with e|e
  · obtain rfl := unique e i k
    obtain ⟨t,ne,zt,tw⟩ := sq z (f (west i)) w u.2.1.flip v.2.1 n
    have bad (p : Touch M t (f (west i))) := ne (d n zt tw u.2.1.flip v.2.1 p)
    rcases cases_minimum h d sq size t with rfl|⟨r,rfl⟩|⟨s,rfl⟩|⟨r,s,p⟩
    · exact new_avoids h d u zt
    · exact bad ((h.2 _ _).mp ((touch_wedge _ _).mpr True.intro))
    · exact disagree (r := i) (s := s) ⟨u.1,u.2.1,zt⟩ ⟨v.1,v.2.1,tw.flip⟩
    · obtain rfl := unique e i r
      exact bad p.2.1.flip
  · obtain rfl := unique e j l
    obtain ⟨t,ne,zt,tw⟩ := sq z (f (east j)) w u.2.2 v.2.2.flip n
    have bad (p : Touch M t (f (east j))) := ne (d n zt tw u.2.2 v.2.2.flip p)
    rcases cases_minimum h d sq size t with rfl|⟨r,rfl⟩|⟨s,rfl⟩|⟨r,s,p⟩
    · exact new_avoids h d u zt
    · exact disagree (r := r) (s := j) ⟨u.1,zt.flip,u.2.2⟩ ⟨v.1,tw,v.2.2⟩
    · exact bad ((h.2 _ _).mp ((touch_wedge _ _).mpr True.intro))
    · obtain rfl := unique e j s
      exact bad p.2.2

/-- A fixed point of the involution gives the entire second arm. -/
theorem into_twist {σ : Option (Fin a) → Option (Fin a)}
    (rev : Function.Involutive σ) (fix : σ none = none) (b : ℕ) :
    Faithful (wedge a b) (Twist.family σ (Option (Fin b))) (fun p => (row p,col p)) := by
  refine ⟨(presents _ _).1,fun x y => ?_⟩
  rw [wedge_eq,(presents _ _).touch,Twist.touch rev]
  have q (x : Option (Fin a)) : none = σ x ↔ none = x :=
    ⟨fun h => rev.injective (fix.trans h),by rintro rfl; exact fix.symm⟩
  cases x <;> cases y <;>
    simp only [row,col,Sum.elim_inl,Sum.elim_inr,id_eq,q,fix,reduceCtorEq,
      true_or,or_true,or_false,false_or]

/-- Even reversibility and full higher feasibility data do not cure
the ambiguity at the minimum. -/
theorem twisted_minimum (large : 2 ≤ a) (wide : 2 ≤ b) :
    ∃ (M : Set (Set (Option (Fin a) × Option (Fin b)))),
      Faithful (wedge a b) M (fun p => (row p,col p)) ∧ Flag M ∧ Connected M ∧
      NoDiamond M ∧ Squares M ∧ Settings M Prod.snd ∧ ¬ NoClaw M := by
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin a := ⟨1,by omega⟩
  let u : Fin b := ⟨0,by omega⟩
  let v : Fin b := ⟨1,by omega⟩
  let σ := Equiv.swap (some x) (some y)
  have rev : Function.Involutive σ := Equiv.swap_apply_self _ _
  have fix : σ none = none := Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _).symm
    (Option.some_ne_none _).symm
  have move : σ (some x) ≠ some x := by
    rw [show σ (some x) = some y from Equiv.swap_apply_left _ _]
    exact fun e => Nat.one_ne_zero (congrArg Fin.val (Option.some.inj e))
  have uv : some u ≠ some v := fun e => Nat.zero_ne_one (congrArg Fin.val (Option.some.inj e))
  exact ⟨_,into_twist rev fix b,Twist.flag rev _,Twist.connected rev _,Twist.noDiamond rev _,
    Twist.squares rev _,Twist.settings rev _,Twist.no_rule rev _ move
      (Option.some_ne_none u).symm uv (Option.some_ne_none v).symm⟩

/-- Universal quantification is over arbitrary finite targets, with
no pre-labelled settings or supplied law. -/
theorem threshold (a b : ℕ) :
    (∀ (F : Type) [Fintype F] (M : Set (Set F)) (f : Points a b → F),
      Faithful (wedge a b) M f → NoDiamond M → Squares M →
      Fintype.card F = (a+1)*(b+1) → ∃ m, Binary.Responds M m) ↔ a ≤ 1 ∨ b ≤ 1 := by
  constructor
  · intro all
    by_contra n
    obtain ⟨M,h,_,_,d,sq,_,bad⟩ := twisted_minimum (a := a) (b := b) (by omega) (by omega)
    obtain ⟨m,p⟩ := all _ M _ h d sq (by
      rw [Fintype.card_prod,Fintype.card_option,Fintype.card_option,
        Fintype.card_fin,Fintype.card_fin])
    exact bad p.roles.noClaw
  · intro small F _ M f h d sq size
    exact (enough_on_arms h d sq size).mpr
      (fun _ _ _ _ _ _ u v _ => thin h d sq size small u v)

#print axioms thin
#print axioms twisted_minimum
#print axioms threshold

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Cross
