import GaloisForLFunctions.HTGeometry.Distinctions.AnonymousAnswers
import GaloisForLFunctions.HTGeometry.Distinctions.LanguageRecovery

/-!
# Recovery by joint answers

Recovery of all statements is injectivity of the observation
vector. This reading of compatibility uses neither operations
on the answers nor comparisons between different experiments.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

def Separates {X : Type*} (A : Set (Setoid X)) :=
  ∀ x y : X, (∀ R ∈ A, R x y) → x = y

theorem joint : Separates (answers '' S) ↔ Recovers S := by
  constructor
  · intro t
    apply recovery_iff.mpr
    intro x k
    apply compl_eq_top.mp
    apply t
    rintro _ ⟨u,a,rfl⟩
    rw [collision,may_compl,k _ a,compl_bot,u.keeps_top.eq]
  intro h x y k
  have e (u) (a : u ∈ S) : u.may x = u.may y := k _ ⟨u,a,rfl⟩
  exact le_antisymm (h.consequences.mpr fun u a => (u.above _).trans (e u a).le)
    (h.consequences.mpr fun u a => (u.above _).trans (e u a).ge)

theorem compatible : Separates {answers u,answers v} ↔ u.Apart v := by
  rw [← recovery,← joint,Set.image_insert_eq,Set.image_singleton]

theorem pullback {I : Type*} {Y : I → Type*} (f : ∀ i, X → Y i) :
    Separates (Set.range (fun i => Setoid.ker (f i))) ↔
      Function.Injective (fun x i => f i x) := by
  constructor
  · intro h x y k
    apply h
    rintro _ ⟨i,rfl⟩
    exact congrFun k i
  exact fun h x y k => h (funext fun i => k _ ⟨i,rfl⟩)

theorem observations {I : Type*} {Y : I → Type*} (f : ∀ i, B → Y i) (U : I → Loss B)
    (e : ∀ i, Setoid.ker (f i) = answers (U i)) :
    Function.Injective (fun x i => f i x) ↔ Recovers (Set.range U) := by
  rw [← pullback f,← joint,← Set.range_comp]
  simp only [e,Function.comp_def]

#print axioms joint
#print axioms compatible
#print axioms pullback
#print axioms observations

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
