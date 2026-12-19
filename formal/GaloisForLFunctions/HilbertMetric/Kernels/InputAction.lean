import GaloisForLFunctions.HilbertMetric.Kernels.StateEvolution

/-!
# Recognizing a polynomial action on states

A linear operation on polynomial signals commuting with the shift descends
exactly when its values on constant signals can be realized by an
intertwiner of the two state advances. The intertwiner is then unique.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L H U : Family ι} {m n d : ℕ}

/-- The action of the shift and the constant inputs determine every history. -/
theorem from_letters (h : Depth N L) (D : VectorPolys ι →ₗ[ℝ] State L)
    (hX : ∀ x, D ((X:ℝ[X]) • x) = advance h (D x))
    (ha : ∀ a, D (letter a) = 0) (x : VectorPolys ι) : D x = 0 := by
  have deeper (j : ℕ) (v : VectorPolys ι) : ∃ w, D v = (advance h ^ j) (D w) := by
    induction j generalizing v with
    | zero => exact ⟨v,by rw [pow_zero];rfl⟩
    | succ j ih =>
      let a := readAt 0 v
      have hz : readAt 0 (v-letter a) = 0 := by rw [map_sub,read_letter];exact sub_self _
      obtain ⟨u,hu⟩ := (read_zero _).mp hz
      obtain ⟨w,hw⟩ := ih u
      refine ⟨w,?_⟩
      rw [sub_eq_iff_eq_add.mp hu,map_add,ha,add_zero,hX,hw,pow_succ']
      rfl
  obtain ⟨v,hv⟩ := deeper N x
  rw [hv,nilpotent]
  rfl

def OnInputs (h : Depth N L) (k : Depth n H) (P : End ℝ (VectorPolys ι))
    (F : State H →ₗ[ℝ] State L) :=
  (∀ x, F (advance k x) = advance h (F x)) ∧
  ∀ a, F (input H a) = L.mkQ (P (letter a))

variable {h : Depth N L} {k : Depth n H} {P : End ℝ (VectorPolys ι)}
  {F G : State H →ₗ[ℝ] State L}

theorem OnInputs.histories (hf : OnInputs h k P F)
    (hp : ∀ x, P ((X:ℝ[X]) • x) = (X:ℝ[X]) • P x) (x : VectorPolys ι) :
    F (H.mkQ x) = L.mkQ (P x) := by
  apply sub_eq_zero.mp
  refine from_letters h (F.comp H.mkQ - L.mkQ.comp P) ?_ ?_ x
  · intro v
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,hp,← advance_mk h,← advance_mk k,
      hf.1,map_sub]
  · intro a
    exact sub_eq_zero.mpr (hf.2 a)

theorem OnInputs.unique (hf : OnInputs h k P F) (hg : OnInputs h k P G) : F = G := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := H.mkQ_surjective z
  apply sub_eq_zero.mp
  refine from_letters h (F.comp H.mkQ - G.comp H.mkQ) ?_ ?_ x
  · intro v
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,← advance_mk k,hf.1,hg.1,map_sub]
  · intro a
    exact sub_eq_zero.mpr ((hf.2 a).trans (hg.2 a).symm)

theorem action_criterion (h : Depth N L) (k : Depth n H) (P : End ℝ (VectorPolys ι))
    (hp : ∀ x, P ((X:ℝ[X]) • x) = (X:ℝ[X]) • P x) :
    (∃! F, OnInputs h k P F) ↔ ∀ x ∈ H, P x ∈ L := by
  constructor
  · rintro ⟨F,hf,_⟩ x hx
    have hz : H.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change L.mkQ (P x) = 0
    rw [← hf.histories hp,hz,map_zero]
  intro he
  let f := H.mapQ L P (fun x hx => he x hx)
  have hf : OnInputs h k P f := by
    refine ⟨?_,fun _ => rfl⟩
    intro z
    obtain ⟨x,rfl⟩ := H.mkQ_surjective z
    change L.mkQ (P ((X:ℝ[X]) • x)) = L.mkQ ((X:ℝ[X]) • P x)
    rw [hp]
  exact ⟨f,hf,fun _ hg => hg.unique hf⟩
end Memory

end
end HilbertMetric.PolynomialFrame
