import GaloisForLFunctions.HTGeometry.Distinctions.RankOfThePooledAnswers

/-!
# Zero-error messages, mergeable summaries and distortion

Any message answering every future context has to distinguish all profiles. An optimal message also permits repeated merging. The same bound determines the attainable approximations of a bit.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

/-- The decoder sees a message about S and an arbitrary future context. -/
def Message (M : Set (Set X)) (Y : Type*) :=
  ∃ (send : Set X → Y) (read : Y → Set X → Prop),
    ∀ S T, read (send S) T ↔ S ∪ T ∈ M

/-- Two compressed messages may themselves be combined. This allows
mixed samples to be processed by an arbitrary binary tree. -/
def Merge (M : Set (Set X)) (Y : Type*) :=
  ∃ (send : Set X → Y) (merge : Y → Y → Y) (read : Y → Prop),
    (∀ S T, merge (send S) (send T) = send (S ∪ T)) ∧
    ∀ S, read (send S) ↔ S ∈ M

theorem merge_message (h : Merge M Y) : Message M Y := by
  obtain ⟨send,m,r,t,l⟩ := h
  exact ⟨send,fun y T => r (m y (send T)),fun S T => by simp only [t,l]⟩

theorem message_embedding (h : Message M Y) : Nonempty (States M ↪ Y) := by
  obtain ⟨send,r,h⟩ := h
  refine ⟨⟨fun s => send (representative s),fun s t e => ?_⟩⟩
  apply Subtype.ext
  rw [← represents_state s,← represents_state t]
  apply Pool.profiles.mpr
  intro T
  exact (h _ T).symm.trans ((iff_of_eq (congrArg (fun y => r y T) e)).trans (h _ T))

theorem merge_of_embedding (e : States M ↪ Y) : Merge M Y := by
  haveI : Nonempty (States M) := ⟨state M ∅⟩
  let undo := Function.invFun e
  let send := fun S => e (state M S)
  let sample := fun y => representative (undo y)
  have b (S) : profile M (sample (send S)) = profile M S := by
    have l : undo (send S) = state M S := Function.leftInverse_invFun e.injective _
    exact (represents_state _).trans (congrArg Subtype.val l)
  exact ⟨send,fun x y => send (sample x ∪ sample y),fun y => sample y ∈ M,
    fun S T => congrArg e (Subtype.ext (combine (b S) (b T))),fun S => same_mark (b S)⟩

theorem free_merge : Merge M Y ↔ Message M Y :=
  ⟨merge_message,fun h => (message_embedding h).elim merge_of_embedding⟩

theorem alphabet [Finite Y] :
    Merge M Y ↔ Few M ∧ Pool.rank M ≤ Nat.card Y := by
  constructor
  · intro h
    obtain ⟨e⟩ := message_embedding (merge_message h)
    exact ⟨Finite.of_injective e e.injective,Nat.card_le_card_of_injective e e.injective⟩
  rintro ⟨k,t⟩
  haveI : Finite (States M) := k
  letI := Fintype.ofFinite (States M)
  letI := Fintype.ofFinite Y
  change Nat.card (States M) ≤ Nat.card Y at t
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at t
  exact (Function.Embedding.nonempty_of_card_le t).elim merge_of_embedding

abbrev Word (b : ℕ) := Fin b → Bool

theorem width {b : ℕ} : Merge M (Word b) ↔ Few M ∧ Nat.clog 2 (Pool.rank M) ≤ b := by
  rw [alphabet,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.card_eq_fintype_card]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- Restricting the class of accepted reconstructions captures any
distortion budget on the final Boolean answers. -/
def Approximate (C : Set (Set (Set X))) (b : ℕ) :=
  ∃ (send : Set X → Word b) (merge : Word b → Word b → Word b) (read : Word b → Prop),
    (∀ S T, merge (send S) (send T) = send (S ∪ T)) ∧ {S | read (send S)} ∈ C

theorem distortion_frontier (C : Set (Set (Set X))) (b : ℕ) :
    Approximate C b ↔ ∃ N ∈ C, Few N ∧ Nat.clog 2 (Pool.rank N) ≤ b := by
  constructor
  · rintro ⟨s,m,r,h,t⟩
    exact ⟨_,t,width.mp ⟨s,m,r,h,fun _ => Iff.rfl⟩⟩
  rintro ⟨N,t,k⟩
  obtain ⟨s,m,r,h,l⟩ := width.mpr k
  exact ⟨s,m,r,h,by rwa [show {S | r (s S)} = N from Set.ext l]⟩

#print axioms merge_message
#print axioms message_embedding
#print axioms merge_of_embedding
#print axioms free_merge
#print axioms alphabet
#print axioms width
#print axioms distortion_frontier

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
