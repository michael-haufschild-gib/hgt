import GaloisForLFunctions.HTGeometry.Distinctions.BinaryCubesWithAnOrigin

/-!
# Counting with a marked occupied row

Allow any additional test depending only on groups. Marking an
occupied row gives independent choices of a grouping, a row and a sign.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {P Q : Set (Set V)} {A B C : Set V} {i j : V}
  {x y o : Finset V} {z : Finset V → ℤ}
  {D E : Set P} {a b : ℤ}

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem unit_sign (b : Bool) : (sign b).natAbs = 1 := by cases b <;> rfl

theorem take_sign (h : a.natAbs = 1) : sign (decide (0 < a)) = a := by
  simp only [sign,decide_eq_true_eq]
  split <;> omega

/-- Restrict by any property of the directions, e.g. survival of interventions. -/
def allowed (d : ℕ) (F : Set (Set V) → Prop) := {P ∈ arrangements V d | F P}

def survivors (d : ℕ) (F : Set (Set V) → Prop) := {z ∈ firsts V d | F (diagram z)}

abbrev Based (d : ℕ) (F : Set (Set V) → Prop) := Σ z : survivors d F, occupied z.val
abbrev Atlas (d : ℕ) (F : Set (Set V) → Prop) := allowed d F × Finset V × Bool

variable {F : Set (Set V) → Prop}

def construct (r : Atlas d F) : Based d F :=
  let P := r.1.val
  let o := r.2.1
  let a := sign r.2.2
  let k := (classification (painted P o a) o d).mpr
    ⟨P,r.1.property.1,a,unit_sign _,rfl⟩
  have eq := (unique_parameters r.1.property.1 (unit_sign r.2.2) o).1
  ⟨⟨painted P o a,k.1,by rw [eq]; exact r.1.property.2⟩,⟨o,k.2⟩⟩

def read (r : Based d F) : Atlas d F :=
  ⟨⟨diagram r.1.val,(data_of_minimum r.1.property.1 r.2.property).1,r.1.property.2⟩,
    r.2.val,decide (0 < r.1.val r.2.val)⟩


theorem construct_weight (r : Atlas d F) :
    (construct r).1.val = painted r.1.val r.2.1 (sign r.2.2) := rfl

theorem construct_origin (r : Atlas d F) : (construct r).2.val = r.2.1 := rfl

theorem read_diagram (r : Based d F) : (read r).1.val = diagram r.1.val := rfl

theorem read_origin (r : Based d F) : (read r).2.1 = r.2.val := rfl

theorem read_polarity (r : Based d F) : (read r).2.2 = decide (0 < r.1.val r.2.val) := rfl

theorem recover_sign (b : Bool) : decide (0 < sign b) = b := by cases b <;> rfl

theorem read_construct (r : Atlas d F) : read (construct r) = r := by
  obtain ⟨e,u⟩ := unique_parameters r.1.property.1 (unit_sign r.2.2) r.2.1
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
  · rw [read_diagram,construct_weight,e]
  · rw [read_origin,construct_origin]
  rw [read_polarity,construct_origin,construct_weight,u,recover_sign]

omit [DecidableEq V] in
private theorem based_ext {r s : Based d F}
    (e : r.1.val = s.1.val) (g : r.2.val = s.2.val) : r = s := by
  rcases r with ⟨⟨z,m⟩,o,a⟩
  rcases s with ⟨⟨w,n⟩,x,b⟩
  change z = w at e
  change o = x at g
  subst w x
  rfl

theorem construct_read (r : Based d F) : construct (read r) = r := by
  obtain ⟨_,a,e⟩ := data_of_minimum r.1.property.1 r.2.property
  refine based_ext ?_ ?_
  · rw [construct_weight,read_diagram,read_origin,read_polarity,take_sign a,e]
  rw [construct_origin,read_origin]

def chart (d : ℕ) (F : Set (Set V) → Prop) : Atlas d F ≃ Based d F :=
  ⟨construct,read,read_construct,construct_read⟩

#print axioms read_construct
#print axioms construct_read
#print axioms chart

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
