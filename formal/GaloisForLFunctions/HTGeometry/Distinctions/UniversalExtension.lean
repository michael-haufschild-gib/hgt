import GaloisForLFunctions.HTGeometry.Distinctions.BoundedExtensions

/-!
# The obstruction left by universal extension

Inside a displaced region it is enough to take suprema of
families whose two-member unions have no nonidentity motion.
With an internal movement in every splittable region each such
family contains at most one distinct nonzero member.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

def RigidSums (B : Type*) [BooleanAlgebra B] :=
  ∀ r : B, Displaced r → ∀ A : Set B, r ∈ upperBounds A →
    (∀ a ∈ A, ∀ b ∈ A, Rigid (a ⊔ b)) → ∃ z, IsLUB A z

theorem rigid_gaps (k : Maximal (Augments S x) T) (b : w.Binary) (l : w ∈ upperBounds T) :
    ∀ a ∈ gaps S x (w.may x), ∀ d ∈ gaps S x (w.may x), Rigid (a ⊔ d) := by
  rintro _ ⟨p,m,rfl⟩ _ ⟨q,n,rfl⟩
  rw [← inf_sup_left,← compl_inf]
  exact rigid_excess k b l (fun _ a => le_inf (m a) (n a))

theorem obstruction : Joins B ↔ Extendible B ∧ RigidSums B := by
  refine ⟨fun h => ⟨h.extension,fun _ d _ m _ => h.interior d _ m⟩,
    fun ⟨e,r⟩ S a => exists_iff.mpr ⟨a,hull_iff.mpr ?_⟩⟩
  intro x
  obtain ⟨T,t,k⟩ := enlarge a x
  obtain ⟨w,b,l⟩ := e _ k.1.1
  obtain ⟨_,p⟩ := r _ (gap_displaced b x) _ (gaps_bound S x _) (rigid_gaps k b l)
  exact ⟨_,from_gaps (upper_answer (fun _ m => l (t m)) x) p⟩

def Mobile (B : Type*) [BooleanAlgebra B] :=
  ∀ r : B, Rigid r → r = ⊥ ∨ IsAtom r

theorem Mobile.sums (k : Mobile B) : RigidSums B := by
  intro _ _ A _ h
  by_cases n : ∃ a ∈ A, a ≠ ⊥
  · obtain ⟨a,m,g⟩ := n
    refine ⟨a,?_,fun _ b => b m⟩
    intro c t
    have e : a ⊔ c ≠ ⊥ := fun j => g (le_bot_iff.mp (le_sup_left.trans j.le))
    have p := (k _ (h a m c t)).resolve_left e
    exact le_sup_right.trans (((p.le_iff_eq g).mp le_sup_left).ge)
  exact ⟨⊥,fun a m => (not_not.mp fun s => n ⟨a,m,s⟩ : a = ⊥).le,fun _ _ => bot_le⟩

theorem atomic_mobile [IsAtomic B] : Mobile B := by
  intro r k
  apply forget_trivial.mp
  by_contra n
  obtain ⟨x,a⟩ := changes n
  obtain ⟨u,l,h,_⟩ := first_witness a
  exact h.1 (k u (elementary_binary h) l)

theorem Mobile.upgrade (k : Mobile B) : Joins B ↔ Extendible B :=
  obstruction.trans (and_iff_left k.sums)

theorem atomic_upgrade [IsAtomic B] : Joins B ↔ Extendible B :=
  atomic_mobile.upgrade

#print axioms rigid_gaps
#print axioms obstruction
#print axioms Mobile.sums
#print axioms atomic_mobile
#print axioms Mobile.upgrade
#print axioms atomic_upgrade

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
