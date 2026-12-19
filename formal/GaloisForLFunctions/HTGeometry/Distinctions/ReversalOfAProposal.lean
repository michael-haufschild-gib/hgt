import GaloisForLFunctions.HTGeometry.Distinctions.SwitchesOnLabels

/-!
# Reversal and compatibility from the recording

The recording specifies which changes are first.
Each order of two changes asks for one outcome agreeing
on all recorded collections. The orders have the same
outcome exactly when the changed readings are disjoint,
for distinct first changes in the exchange case.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

theorem Exchanges.unique (k : Faithful (family r))
    (t : Exchanges r D i₁ i₂) (l : Exchanges r E i₁ i₂) : D = E := by
  have a {D E} (d : Exchanges r D i₁ i₂) (e : Exchanges r E i₁ i₂) (x) : D x ⊆ E x := by
    intro y m
    obtain ⟨z,q⟩ := e.1 x
    have s := k y z (fun i => (d.2 x y m i).trans (e.2 x z q i).symm)
    exact s.symm ▸ q
  exact funext fun x => Set.Subset.antisymm (a t l x) (a l t x)

theorem ExchangeLaw.exact (l : ExchangeLaw r) (h : Adequate r)
    (n : i₁ ≠ i₂) : ∃! D, First r D ∧ Exchanges r D i₁ i₂ := by
  obtain ⟨D,t,p⟩ := l.1 _ _ n
  exact ⟨D,⟨t,p⟩,fun E m => m.2.unique (l.faithful h) p⟩

theorem ExchangeLaw.first_iff (l : ExchangeLaw r) (h : Adequate r) :
    First r D ↔ ∃ i j, i ≠ j ∧ Exchanges r D i j := by
  refine ⟨l.2 _,?_⟩
  rintro ⟨i,j,n,p⟩
  obtain ⟨E,t,q⟩ := l.1 _ _ n
  exact q.unique (l.faithful h) p ▸ t

theorem ExchangeLaw.pair (l : ExchangeLaw r) (t : First r D) :
    ∃ i j, i ≠ j ∧ affected r D = {i,j} := by
  obtain ⟨i,j,n,p⟩ := l.2 _ t
  exact ⟨i,j,n,affected_eq i j n p⟩

theorem ExchangeLaw.law [Nonempty (decoded r)] (l : ExchangeLaw r) (h : Adequate r) :
    UniqueLaw r := (l.deterministic h).law h

theorem ExchangeLaw.reverse (l : ExchangeLaw r) (h : Adequate r) (t : First r D) :
    ∀ K, After r D D K ↔ K = point id := by
  obtain ⟨i,j,_,m⟩ := l.2 _ t
  letI : Nonempty (decoded r) := ⟨i⟩
  obtain ⟨p,rfl⟩ := l.deterministic h _ t.1
  have a := interpret_switch.mpr m
  have e : p ∘ p = id := ((a.comp a).id_iff (l.faithful h)).mpr
    (funext fun x => switch_cancel i j x)
  intro K
  rw [(l.law h).outcome t.1 t.1,compose_point,e]

theorem ExchangeLaw.compatible (l : ExchangeLaw r) (h : Adequate r)
    (t : First r D) (u : First r E) (n : D ≠ E) :
    Compatible r D E ↔ Disjoint (affected r D) (affected r E) := by
  obtain ⟨i,j,a,b⟩ := l.2 _ t
  obtain ⟨k,m,c,d⟩ := l.2 _ u
  letI : Nonempty (decoded r) := ⟨i⟩
  obtain ⟨p,rfl⟩ := l.deterministic h _ t.1
  obtain ⟨q,rfl⟩ := l.deterministic h _ u.1
  have f := interpret_switch.mpr b
  have g := interpret_switch.mpr d
  have z : switch i j ≠ switch k m :=
    fun e => n (congrArg point (f.unique (e.symm ▸ g) (l.faithful h)))
  rw [(l.law h).compatible t.1 u.1,f.commute g (l.faithful h),switch_order a c z,
    affected_eq i j a b,affected_eq k m c d]

#print axioms Exchanges.unique
#print axioms ExchangeLaw.exact
#print axioms ExchangeLaw.first_iff
#print axioms ExchangeLaw.pair
#print axioms ExchangeLaw.law
#print axioms ExchangeLaw.reverse
#print axioms ExchangeLaw.compatible

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
