import GaloisForLFunctions.HTGeometry.Distinctions.OriginalEndpoints

/-!
# Every minimal or maximal solution is an endpoint

On any free principal piece we may still improve an original
solution in either direction. Density then forces every
extremal solution to coincide with the completed endpoint.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

theorem lowest (h : Minimal (· ∈ solutions a R) u) : lift u = least a R := by
  have d : distance a (lift u) ≤ R := h.1
  rw [common_least d,at_left]
  intro P k
  apply fixed.mpr
  apply ((lift u).adjoint _ _).mpr
  apply from_below.mpr
  intro x m
  have j : u.retain x ∈ solutions a R := by
    apply (recenter d).mpr
    rw [lift_retain]
    exact keep_more (m.trans k)
  have t : u ≤ u.retain x := h.2 j (u.retain_le x)
  exact (lifted_fixed.mpr (weaker.mp t x (u.retain_keeps x))).ge.mpr m

theorem locally_full (h : Maximal (· ∈ solutions a R) u)
    (m : principal x ≤ (lift u).must R) :
    forget (principal (u.may x)) ≤ lift u := by
  have d : distance a (lift u) ≤ R := h.1
  have k : (lift u).Keeps (principal (u.may x)) := lifted_fixed.mpr (u.keeps_may _)
  have t : principal (u.may x) ≤ R := by
    rw [← restricts u _,adjoint]
    exact m
  have b := (original_ends (show Realized ((lift u).must (principal (u.may x)))
    from ⟨_,k.lower⟩)).2
  obtain ⟨v,g,_⟩ := descends.mp b
  have e := restricts_iff.mp g
  have j : v ∈ solutions a R := by
    apply (recenter d).mpr
    rw [← e]
    exact erase_more t
  have l : u ≤ v := lift_order.mp (e ▸ (ball.mp (center _ _)).2)
  have z := (greatest_order.mp (e.le.trans (lift_order.mpr (h.2 j l)))).2
  rwa [k.lower] at z

theorem highest (h : Maximal (· ∈ solutions a R) u) : lift u = greatest a R := by
  have d : distance a (lift u) ≤ R := h.1
  rw [common_greatest d,at_right]
  apply weaker.mpr
  intro P k
  rw [forget_keeps]
  by_cases t : (lift u).must R ≤ P
  · exact .inl t
  right
  apply from_below.mpr
  intro x m
  by_contra n
  apply t
  apply from_below.mpr
  intro y l
  have z : principal (x ⊔ y) ≤ (lift u).must R := (prime_sup _ _).le.trans (sup_le m l)
  have b := forget_keeps.mp (weaker.mp (locally_full h z) P k)
  have s : principal (x ⊔ y) ≤ principal (u.may (x ⊔ y)) :=
    principal_le_principal.mpr (u.above _)
  have p := b.resolve_right fun w => n (principal_le_principal.mpr le_sup_left |>.trans
    (s.trans w))
  exact (principal_le_principal.mpr le_sup_right).trans (s.trans p)

theorem minimal_solution :
    Minimal (· ∈ solutions a R) u ↔ IsLeast (solutions a R) u := by
  refine ⟨fun h => ⟨h.1,fun v m => lift_order.mp ?_⟩,
    fun h => ⟨h.1,fun _ m _ => h.2 m⟩⟩
  rw [lowest h]
  exact (inside_iff.mp m).1

theorem maximal_solution :
    Maximal (· ∈ solutions a R) u ↔ IsGreatest (solutions a R) u := by
  refine ⟨fun h => ⟨h.1,fun v m => lift_order.mp ?_⟩,
    fun h => ⟨h.1,fun _ m _ => h.2 m⟩⟩
  rw [highest h]
  exact (inside_iff.mp m).2

#print axioms lowest
#print axioms locally_full
#print axioms highest
#print axioms minimal_solution
#print axioms maximal_solution

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
