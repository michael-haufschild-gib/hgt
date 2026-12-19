import GaloisForLFunctions.HTGeometry.Distinctions.FiveSuffice

/-!
# Sharpness at four and five readings

The projection with three two-element fibres needs
five readings. Adding one input in each of two fibres
allows four. Here the latter example uses three triples.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

def doubledAnswer (x : Fin 3 × Bool) := x.1

def tripledAnswer (x : Fin 3 × Fin 3) := x.1

theorem five_is_sharp : Occurs 2 doubledAnswer I ↔ AtLeast 5 I := by
  have t : ThreeTwins doubledAnswer :=
    ⟨(0,false),(1,false),(2,false),by decide,by decide,by decide,
      ⟨(0,true),rfl,by decide⟩,⟨(1,true),rfl,by decide⟩,⟨(2,true),rfl,by decide⟩⟩
  have l : ¬TwoTriples doubledAnswer := by
    rintro ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,_,_,_,_,_,⟨_,_,_,⟨p,q⟩,_⟩,⟨⟨h,k,m⟩,_⟩⟩
    change a = b at p
    change a = c at q
    subst b c
    cases x <;> cases y <;> cases z <;> first | exact h rfl | exact k rfl | exact m rfl
  exact two_break.trans ⟨fun k => (k.resolve_left (fun b => l b.2)).1,
    fun p => .inr ⟨p,t⟩⟩

theorem four_is_sharp : Occurs 2 tripledAnswer I ↔ AtLeast 4 I := by
  have t : TwoTriples tripledAnswer :=
    ⟨(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),
      ⟨by decide,by decide,by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
      ⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,by decide⟩⟩
  exact ⟨fun k => (minimum_two k).1,fun p => t.occurs.raise (by decide) p⟩

theorem third_is_sharp :
    ∃ F : Fin 5 → (Fin 3 × Bool) → Set (Fin 3 × Bool),
      Depth 2 F doubledAnswer ∧ ¬ Depth 3 F doubledAnswer :=
  five_is_sharp.mpr ⟨Function.Embedding.refl _⟩

#print axioms five_is_sharp
#print axioms four_is_sharp
#print axioms third_is_sharp

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
