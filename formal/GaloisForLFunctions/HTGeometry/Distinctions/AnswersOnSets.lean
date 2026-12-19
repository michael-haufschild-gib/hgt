import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryOfReadings
import GaloisForLFunctions.HTGeometry.Distinctions.JointAnswers
import GaloisForLFunctions.HTGeometry.CompletionKernelPairTransversalityLaw
import GaloisForLFunctions.HTGeometry.SourceTestPartitionUniversality

/-!
# From point readings to answers on sets

The pointwise kernel criterion gives exactly the order
of lost languages. Recording an unnamed collection gives
the image of the input set. Its collisions are precisely
the answer classes of the associated loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

theorem sufficient_range :
    read f ≤ read g ↔ FactorsThroughRange f g :=
  read_order.trans (factorsThroughRange_iff_kernelRefines _ _).symm

def queries (u : Loss (Set X)) : SourceTestPresentation X where
  Test := {A : Set X // u.Keeps A}
  responds x A := x ∈ A.val

theorem observations_same (u : Loss (Set X)) :
    (queries u).observationalSetoid = same u := by
  apply Setoid.ext
  intro x y
  exact ⟨fun h _ t => h ⟨_,t⟩,fun h A => h _ A.property⟩

theorem every_partition (s : Setoid X) :
    read (observation (byRelation s)) =
      byRelation (SourceTestPresentation.quotientRecognizer s).observationalSetoid := by
  rw [read_all,SourceTestPresentation.quotientRecognizer_observationalSetoid_eq]

def reportSet (f : X → Y) (A : Set X) := f '' A

theorem report_at : f x ∈ reportSet f A ↔ x ∈ (read f).may A :=
  ⟨fun ⟨y,m,k⟩ => ⟨y,k.symm,m⟩,fun ⟨y,k,m⟩ => ⟨y,m,k.symm⟩⟩

theorem report_eq :
    reportSet f A = reportSet f D ↔ (read f).may A = (read f).may D := by
  refine ⟨fun e => Set.ext fun x => by rw [← report_at,e,report_at],fun l => ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,t,rfl⟩
    exact report_at.mpr (l ▸ (read f).above A t)
  rintro _ ⟨x,t,rfl⟩
  exact report_at.mpr (l.symm ▸ (read f).above D t)

theorem report_kernel (f : X → Y) :
    Setoid.ker (reportSet f) = Answers.answers (read f) :=
  Setoid.ext fun _ _ => report_eq

variable {V : I → Type*} (F : ∀ i, X → V i)

theorem reporting :
    ObservationFamilyRecovers (fun i => reportSet (F i)) id ↔
      Recovers (Set.range fun i => read (F i)) := by
  rw [← Answers.observations _ _ (fun i => report_kernel (F i))]
  exact ⟨fun h A D e => h A D (congrFun e),fun h A D t => h (funext t)⟩

#print axioms sufficient_range
#print axioms observations_same
#print axioms every_partition
#print axioms report_at
#print axioms report_eq
#print axioms report_kernel
#print axioms reporting

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
