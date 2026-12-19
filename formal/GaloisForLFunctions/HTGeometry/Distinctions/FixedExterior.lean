import GaloisForLFunctions.HTGeometry.Distinctions.SignCorrection

/-!
# Weights carried by cubes with a fixed exterior

Each full cube supplies one freely assignable coefficient.
Its alternating corner weights have exactly one least detector.
Every discrepancy requiring all places of the cube is a unique
combination of these contributions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

def sheet (A S : Set I) (r : R) (T : Set I) :=
  if T \ A = S then sign T r else 0

omit [Fintype I] in
theorem supports_sheet (c : S ∈ contexts C A) (r : R) :
    Supported C (sheet A S r) :=
  fun T n => if_neg (fun e => n (c.2 T e))

theorem requires_sheet (A S : Set I) (r : R) : Requires (sheet A S r) A := by
  apply factor.mpr
  intro U V e
  unfold sheet
  rw [e]
  split
  · rw [twice,twice]
  rw [sign_zero,sign_zero]

omit [Fintype I] in
theorem both_domains (g : T ∈ block entry A S) (e : T \ A = S \ A) : T = S := by
  ext i
  by_cases u : i ∈ A
  · exact match_iff.mp g i u
  exact match_iff.mp (exterior.mpr e) i u

theorem value_sheet (b : S \ A = S) (r : R) :
    total (sheet A S r) (block entry A S) = sign S r := by
  refine Eq.trans ?_ (total_one (sheet A S r) S |>.trans (if_pos b))
  apply Finset.sum_congr rfl
  intro T _
  by_cases e : T = S
  · subst T
    rw [if_pos (show S ∈ block entry A S from fun _ _ => (entry _).refl _),
      if_pos (show S ∈ ({S} : Set (Set I)) from rfl)]
  rw [if_neg (show T ∉ ({S} : Set (Set I)) from e)]
  by_cases g : T ∈ block entry A S
  · rw [if_pos g]
    exact if_neg fun w => e (both_domains g (w.trans b.symm))
  rw [if_neg g]

theorem sheet_test (c : S ∈ contexts C A) {r : R} (n : r ≠ 0) :
    ∀ B, Detects entry (sheet A S r) B ↔ A ⊆ B :=
  principal.mp ⟨requires_sheet A S r,S,by rw [value_sheet c.1]; exact sign_ne S n⟩

theorem necessity (s : Supported C w) (h : Requires w A) (n : w ≠ 0) :
    A ∈ fixedOutside C := by
  apply contexts_iff.mp
  have z : ∃ S, w S ≠ 0 := by_contra fun k =>
    n (funext fun i => by_contra fun p => k ⟨i,p⟩)
  obtain ⟨S,p⟩ := z
  exact ⟨_,supported_context h s p⟩

theorem common_iff :
    A ∈ fixedOutside C ↔
      ∃ w : Set I → ℤ, Supported C w ∧ ∀ B, Detects entry w B ↔ A ⊆ B := by
  constructor
  · intro a
    obtain ⟨S,s⟩ := contexts_iff.mpr a
    exact ⟨_,supports_sheet s 1,sheet_test s one_ne_zero⟩
  rintro ⟨w,t,k⟩
  obtain ⟨g,S,n⟩ := principal.mpr k
  exact necessity t g (fun e => n (by rw [e]; simp [total]))

def paint (C : Set (Set I)) (A : Set I) (u : contexts C A → R) (T : Set I) :=
  sign T (if v : T \ A ∈ contexts C A then u ⟨_,v⟩ else 0)

omit [Fintype I] in
theorem supported_paint (u : contexts C A → R) : Supported C (paint C A u) := by
  intro T n
  rw [paint,dif_neg (show T \ A ∉ contexts C A from fun c => n (c.2 T rfl)),sign_zero]

theorem requires_paint (u : contexts C A → R) : Requires (paint C A u) A := by
  refine factor.mpr fun S T t => ?_
  simp only [paint,twice,t]

def coefficients (C : Set (Set I)) (A : Set I) (R : Type*) [AddCommGroup R] :
    {w : Set I → R // Supported C w ∧ Requires w A} ≃ (contexts C A → R) where
  toFun w S := sign S.val (w.val S.val)
  invFun u := ⟨paint C A u,supported_paint u,requires_paint u⟩
  left_inv w := by
    apply Subtype.ext
    funext T
    change paint C A (fun S => sign S.val (w.val S.val)) T = w.val T
    unfold paint
    by_cases v : T \ A ∈ contexts C A
    · rw [dif_pos v]
      have t := factor.mp w.property.2 T (T \ A) (base T A)
      change sign T (sign (T \ A) _) = _
      rw [t,twice]
    have t : w.val T = 0 := by_contra fun n => v (supported_context w.property.2 w.property.1 n)
    rw [dif_neg v,sign_zero,t]
  right_inv u := by
    funext S
    change sign S.val (paint C A u S.val) = _
    simp only [paint,twice,S.property.1,dif_pos S.property]

#print axioms requires_sheet
#print axioms value_sheet
#print axioms sheet_test
#print axioms necessity
#print axioms common_iff
#print axioms supported_paint
#print axioms requires_paint
#print axioms coefficients

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
