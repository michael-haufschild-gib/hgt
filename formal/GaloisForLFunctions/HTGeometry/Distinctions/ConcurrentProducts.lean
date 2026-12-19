import GaloisForLFunctions.HTGeometry.Distinctions.UnionsOfCompatibleReports

/-!
# Common language of an arbitrary compatible family

The upper report of the product is forced by taking the
least upper bound of all answers and the input. This is a
loss even when the factors are not binary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

variable {S T : Set (Loss B)} {F : B → B}

def Products (B : Type v) [BooleanAlgebra B] :=
  ∀ S : Set (Loss B), S.Pairwise Apart → ∃! u : Loss B, Hull S u.may

def Intersections (B : Type v) [BooleanAlgebra B] :=
  ∀ S : Set (Loss B), S.Pairwise Apart →
    ∃ u : Loss B, ∀ x, u.Keeps x ↔ ∀ v ∈ S, v.Keeps x

theorem closed_answers (h : Hull S F) (l : S.Pairwise Apart) (x : B) :
    F (F x) = F x := by
  apply h.fixed.mpr
  intro u m
  apply fixed.mpr
  rw [adjoint,h]
  refine ⟨(u.adjoint _ _).mp (h.upper m x),fun v n => (u.adjoint _ _).mp ?_⟩
  rcases eq_or_ne u v with rfl|p
  · rw [twice]
    exact h.upper n _
  rw [(l m n p).composite]
  exact sup_le (h.upper m x) (h.upper n x)

theorem unique_product (h : Hull S u.may) (k : Hull S v.may) : u = v :=
  Loss.ext fun _ => le_antisymm ((h _ _).mpr ((k _ _).mp le_rfl))
    ((k _ _).mpr ((h _ _).mp le_rfl))

theorem product_is_join (h : Hull S u.may) : IsLUB S u := by
  refine ⟨fun v m => order.mpr (h.upper m),fun v m => order.mpr fun x => ?_⟩
  exact (h x _).mpr ⟨v.above x,fun w l => order.mp (m l) x⟩

theorem Crossing.products (k : Crossing B) : Products B := by
  intro S l
  obtain ⟨F,t⟩ := k.hull l
  let u : Loss B := ⟨F,t.extensive,t.monotone,closed_answers t l,fun _ m =>
    t.fixed.mpr fun v n => (t.fixed.mp m v n).neg⟩
  exact ⟨u,t,fun _ w => unique_product w t⟩

theorem Products.intersections (k : Products B) : Intersections B := by
  intro S l
  obtain ⟨u,t,_⟩ := k S l
  exact ⟨u,fun _ => t.fixed⟩

theorem Intersections.erasures (k : Intersections B) : Erasures B := by
  intro I p d
  let S := Set.range fun i => forget (p i)
  have h : S.Pairwise Apart := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ n x y
    have m : i ≠ j := fun e => n (by rw [e])
    exact Disjoint.mono (forget_doubt _ _) (forget_doubt _ _) (d m)
  obtain ⟨v,b⟩ := k S h
  refine ⟨v,fun x => ?_⟩
  rw [b]
  refine ⟨fun g i => forget_keeps.mp (g _ (Set.mem_range_self i)),?_⟩
  rintro m _ ⟨i,rfl⟩
  exact forget_keeps.mpr (m i)

theorem intersections : Intersections B ↔ Products B :=
  ⟨fun h => h.erasures.crossing.products,Products.intersections⟩

theorem products : Products B ↔ Helly B :=
  ⟨fun h => erasing.mp h.intersections.erasures,fun h => (crossing.mp h.original).products⟩

#print axioms closed_answers
#print axioms unique_product
#print axioms product_is_join
#print axioms Crossing.products
#print axioms Products.intersections
#print axioms Intersections.erasures
#print axioms intersections
#print axioms products

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
