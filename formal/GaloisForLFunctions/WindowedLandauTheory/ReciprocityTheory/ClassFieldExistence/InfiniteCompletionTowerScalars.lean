import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances

/-! The canonical maps between infinite completions compose along a
tower, as can be checked on the dense image of the base field. -/

namespace NumberField.LiesOver

open InfinitePlace

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L]
  [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  (v : InfinitePlace K) (w : InfinitePlace L) (u : InfinitePlace M)
  [w.1.LiesOver v.1] [u.1.LiesOver w.1] [u.1.LiesOver v.1]

scoped instance infiniteCompletionIsScalarTower :
    IsScalarTower v.Completion w.Completion u.Completion := by
  letI : IsScalarTower K L w.Completion := .of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower L M u.Completion := .of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K M u.Completion := .of_algebraMap_eq fun _ => rfl
  apply IsScalarTower.of_algebraMap_eq
  have h := (InfinitePlace.Completion.denseRange_coe v).equalizer
    (continuous_completionMap (v := v) (w := u))
    ((continuous_completionMap (v := w) (w := u)).comp
      (continuous_completionMap (v := v) (w := w))) (funext fun x => by
      change algebraMap v.Completion u.Completion (algebraMap K v.Completion x.ofAbs) =
        algebraMap w.Completion u.Completion
          (algebraMap v.Completion w.Completion (algebraMap K v.Completion x.ofAbs))
      rw [← IsScalarTower.algebraMap_apply K v.Completion u.Completion,
        ← IsScalarTower.algebraMap_apply K v.Completion w.Completion,
        IsScalarTower.algebraMap_apply K L w.Completion,
        ← IsScalarTower.algebraMap_apply L w.Completion u.Completion,
        IsScalarTower.algebraMap_apply L M u.Completion,
        IsScalarTower.algebraMap_apply K M u.Completion,
        ← IsScalarTower.algebraMap_apply K L M])
  exact congrFun h

end NumberField.LiesOver
