import GaloisForLFunctions.HTGeometry.Distinctions.PrefixConstraints

/-!
# A mixed example requiring three iterations

Match two copies of each prefix event. The first copy lives
in the algebra of prefix events. The second lives in the whole
power set. Singletons in the second copy become free first.
The first copy is then invisible and becomes entirely free.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

namespace Streams

abbrev Mixed := algebra × Set Space

def paired : Set Mixed := {x | x.1.val = x.2}

variable {x y z : Mixed}

theorem membership : x ∈ paired ↔ x.1.val = x.2 := Iff.rfl

theorem replacement : Free paired x ↔ x ∈ paired := by
  refine ⟨fun t => ?_,?_⟩
  · have l := t ⊤ rfl ⊥ rfl
    rwa [patch,top_inf_eq,bot_inf_eq,sup_bot_eq] at l
  intro h a i b j
  change a.1.val ∩ x.1.val ∪ b.1.val ∩ x.1.valᶜ = a.2 ∩ x.2 ∪ b.2 ∩ x.2ᶜ
  rw [membership.mp i,membership.mp j,membership.mp h]

theorem both_nonempty (h : Free paired x) (n : x ≠ ⊥) :
    x.1 ≠ ⊥ ∧ x.2 ≠ ∅ := by
  have l := membership.mp (replacement.mp h)
  have j : x.2 ≠ ∅ := fun e => n (Prod.ext (Subtype.ext (l.trans e)) e)
  exact ⟨fun t => j (l.symm.trans (congrArg Subtype.val t)),j⟩

def atom (s : Space) : Mixed := (⊥,{s})

theorem paired_new (s : Space) : New paired (atom s) := by
  apply nowhere.mpr
  intro p h n
  have k := membership.mp (replacement.mp h)
  obtain ⟨A,t,m,l,g⟩ := escape (show Prefix p.2 from k ▸ p.1.property)
    (both_nonempty h n).2 s
  have j : (⟨A,t⟩ : algebra) ≤ p.1 := (show A ⊆ p.1.val by rw [k]; exact l)
  refine ⟨(⟨A,t⟩,A),replacement.mpr rfl,fun e => m (congrArg Prod.snd e),
    ⟨j,l⟩,disjoint_iff.mpr (Prod.ext ?_ ?_)⟩
  · exact inf_bot_eq _
  exact (Set.disjoint_singleton_right.mpr g).eq_bot

theorem horizontal_empty (h : New paired x) : x.1 = ⊥ := by
  by_contra n
  obtain ⟨q,t,m,l,g⟩ := nowhere.mp h (x.1,x.1.val) (replacement.mpr rfl)
    (fun e => n (congrArg Prod.fst e))
  exact (both_nonempty t m).1 (le_bot_iff.mp
    ((le_inf le_rfl l.1).trans g.le_bot.1))

theorem second_paired : x ∈ normalize (normalize paired) ↔ x.2 = ⊤ := by
  constructor
  · intro h
    exact top_unique fun s _ => ((paired_new s).exact h).2 (Set.mem_singleton s)
  intro h
  apply second.mpr
  constructor
  · intro p i n d
    apply (both_nonempty i n).2
    have e : x.2 ⊓ p.2 ≤ ⊥ := d.le_bot.2
    rw [h,top_inf_eq] at e
    exact le_bot_iff.mp e
  intro r t
  exact ⟨(horizontal_empty t).le.trans bot_le,le_top.trans h.ge⟩

theorem every_free (p : Mixed) : Free (normalize (normalize paired)) p := by
  intro a i b j
  apply second_paired.mpr
  change a.2 ⊓ p.2 ⊔ b.2 ⊓ p.2ᶜ = ⊤
  rw [second_paired.mp i,second_paired.mp j,top_inf_eq,top_inf_eq,sup_compl_eq_top]

theorem third_paired : normalize (normalize (normalize paired)) = {⊤} := by
  ext x
  constructor
  · intro h
    exact compl_eq_bot.mp (by_contra fun n =>
      h _ (every_free xᶜ) n disjoint_compl_right)
  rintro rfl p _ n d
  exact n (d.symm.eq_bot_of_le le_top)

theorem three_steps : normalize paired ≠ paired ∧
    normalize (normalize paired) ≠ normalize paired ∧
    normalize (normalize (normalize paired)) ≠ normalize (normalize paired) := by
  have h : (⊤ : Mixed) ≠ ⊥ :=
    fun e => Set.univ_nonempty.ne_empty (congrArg Prod.snd e)
  refine ⟨empty_fails h rfl,?_,?_⟩
  · intro e
    have l := stabilization.mp e _ (paired_new fun _ => false)
    exact Set.singleton_ne_empty _ (congrArg Prod.snd l)
  rw [third_paired]
  intro e
  have t : ((⊥,⊤) : Mixed) ∈ normalize (normalize paired) := second_paired.mpr rfl
  rw [← e] at t
  have m : (⊥ : algebra) = ⊤ := congrArg Prod.fst (show ((⊥,⊤) : Mixed) = ⊤ from t)
  exact Set.univ_nonempty.ne_empty (congrArg Subtype.val m.symm)

end Streams

#print axioms Streams.replacement
#print axioms Streams.paired_new
#print axioms Streams.horizontal_empty
#print axioms Streams.second_paired
#print axioms Streams.every_free
#print axioms Streams.third_paired
#print axioms Streams.three_steps

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
