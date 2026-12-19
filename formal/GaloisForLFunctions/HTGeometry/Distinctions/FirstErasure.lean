import GaloisForLFunctions.HTGeometry.Distinctions.OccurrenceData

/-!
# Why the occurrence data suffice

For each predictable question, either every change in a word
transmits its answer, or the first change erasing that answer
determines all dependence on the suffix. The result in both
cases is determined by first occurrences and their parities.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

variable {Q : Set X} {y : X}

def Transmits (F : I → X → X) (Q : Set X) (w : List I) :=
  ∀ i ∈ letters w, Uniform (F i) Q

theorem sign_run (t : Transmits F Q w) (x : X) :
    (run F w x ∈ Q ↔ x ∈ Q) ↔ parity w ∈ vanishes (flips F Set.univ Q) := by
  induction w with
  | nil => exact iff_of_true Iff.rfl (vanishes_linear _).1
  | cons i w ih =>
    have e := t i (List.mem_cons.mpr (Or.inl rfl))
    have l : Transmits F Q w := fun _ a => t _ (List.mem_cons.mpr (Or.inr a))
    have s : i ∉ flips F Set.univ Q ↔ (F i (run F w x) ∈ Q ↔ run F w x ∈ Q) :=
      ⟨fun n => by_contra fun u => n ⟨Set.mem_univ _,_,u⟩,fun p b => by
        obtain ⟨z,d⟩ := b.2
        exact d ((e.same _ z).mp p)⟩
    rw [run,Function.comp_apply,parity,mask_sum _ (Set.finite_singleton _) (parity_finite _),
      mask_one,s,← ih l]
    tauto

theorem by_sign (a : Transmits F Q w) (b : Transmits F Q v) (e : parity w = parity v)
    (r : x ∈ Q ↔ y ∈ Q) : run F w x ∈ Q ↔ run F v y ∈ Q := by
  have k := sign_run a x
  rw [e,← sign_run b y,r] at k
  tauto

theorem stop_or_transmit (t : Q ∈ questions F Set.univ) (w : List I) :
    Transmits F Q w ∨ ∃ i ∈ letters w, Constant (F i) Q ∧ Transmits F Q (prior i w) := by
  induction w with
  | nil => exact Or.inl fun _ a => (List.mem_nil_iff _).mp a |>.elim
  | cons j w h =>
    rcases dichotomy.mp (t _ (Set.mem_univ j)) with k|k
    · refine Or.inr ⟨j,List.mem_cons.mpr (Or.inl rfl),k,?_⟩
      rw [prior,if_pos rfl]
      exact fun _ a => (List.mem_nil_iff _).mp a |>.elim
    have step (w : List I) (s : Transmits F Q w) : Transmits F Q (j :: w) := by
      intro i a
      rcases List.mem_cons.mp a with rfl|u
      · exact k
      exact s i u
    rcases h with l|⟨i,p,a,b⟩
    · exact Or.inl (step _ l)
    refine Or.inr ⟨i,List.mem_cons.mpr (Or.inr p),a,?_⟩
    rw [prior]
    split
    · exact fun _ m => (List.mem_nil_iff _).mp m |>.elim
    exact step _ b

theorem stopped (a : i ∈ letters w) (b : i ∈ letters v)
    (c : Constant (F i) Q) (p : Transmits F Q (prior i w)) (r : Transmits F Q (prior i v))
    (e : signs w i = signs v i) (x y : X) : run F w x ∈ Q ↔ run F v y ∈ Q := by
  obtain ⟨z,s⟩ := split_prior a
  obtain ⟨u,t⟩ := split_prior b
  rw [s,t,run_join,run_join,Function.comp_apply,Function.comp_apply,run,run]
  exact by_sign p r e (c _ _)

theorem Same.sufficient (a : Same w v) : word (visible I) w = word (visible I) v := by
  funext X F h x
  apply observable_iff.mp h
  intro Q t
  rcases stop_or_transmit t w with l|⟨i,u,c,g⟩
  · have b : Transmits F Q v := by unfold Transmits; rw [← a.1]; exact l
    exact by_sign l b a.2.2.1 Iff.rfl
  have p : Transmits F Q (prior i v) := by
    intro j m
    exact g _ ((congrFun a.2.1 i).ge m)
  exact stopped u (a.1.le u) c g p (congrFun a.2.2.2 i) x x

#print axioms sign_run
#print axioms by_sign
#print axioms stop_or_transmit
#print axioms stopped
#print axioms Same.sufficient

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
