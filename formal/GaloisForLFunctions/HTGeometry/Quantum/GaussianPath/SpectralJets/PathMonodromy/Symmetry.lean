import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Loop
import Mathlib.GroupTheory.Perm.ClosureSwap

/-! # The split plane generates the full permutation group -/

open Matrix Equiv
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {θ J : Type} {D : ℕ} [Fintype J] [DecidableEq J]

private theorem spare (h : 3 ≤ Fintype.card J) (a b : J) :
    ∃ c : J, a ≠ c ∧ b ≠ c := by
  have hc : ({a,b} : Finset J).card < (Finset.univ : Finset J).card := by
    rw [Finset.card_univ]
    exact (Finset.card_insert_le _ _).trans_lt (by rw [Finset.card_singleton]; exact h)
  obtain ⟨c,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨c,fun he => hn (by simp [he]),fun he => hn (by simp [he])⟩

/-- The two layers form a complete bipartite graph minus the matching
of equal old labels. A spare old label connects any same-layer pair. -/
theorem generate (q : J × Bool ≃ Fin D) (h : 3 ≤ Fintype.card J)
    (S : Submonoid (Perm (Fin D)))
    (hedge : ∀ a b : J, a ≠ b → swap (q (a,false)) (q (b,true)) ∈ S)
    (σ : Perm (Fin D)) : σ ∈ S := by
  have hrev (a b : J) (hab : a ≠ b) : swap (q (a,true)) (q (b,false)) ∈ S :=
    by rw [Equiv.swap_comm]; exact hedge b a hab.symm
  have same (a b : J) (s : Bool) : swap (q (a,s)) (q (b,s)) ∈ S := by
    obtain ⟨c,hac,hbc⟩ := spare h a b
    cases s
    · exact SubmonoidClass.swap_mem_trans S (hedge a c hac) (hrev c b hbc.symm)
    · exact SubmonoidClass.swap_mem_trans S (hrev a c hac) (hedge c b hbc.symm)
  refine Perm.swap_induction_on (motive := fun e => e ∈ S) σ S.one_mem ?_
  intro τ i j _ hτ
  refine S.mul_mem ?_ hτ
  obtain ⟨⟨a,s⟩,rfl⟩ := q.surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := q.surjective j
  obtain ⟨c,hac,_⟩ := spare h a b
  cases s <;> cases t
  · exact same a b false
  · exact SubmonoidClass.swap_mem_trans S (hedge a c hac) (same c b true)
  · exact SubmonoidClass.swap_mem_trans S (hrev a c hac) (same c b false)
  · exact same a b true

def fullLoops (A : Pencil θ D) (p : θ → ℂ) (f : Fin D → ℂ) : Prop :=
  ∀ σ : Perm (Fin D), Nonempty (LabeledPolynomialMatrixPath A p p f (f ∘ σ))

theorem split_fullLoops (hcard : 3 ≤ Fintype.card J)
    {A : Pencil θ D} {P : ℂ × ℂ → θ → ℂ} {E : J → ℝ} {M : Matrix J J ℂ}
    (hp : Continuous P) (h : realizes A P E M) (he : Function.Injective E)
    (hg : distinctGaps E) (hM : M.IsHermitian) (hm : ∀ a b, a ≠ b → M a b ≠ 0)
    {q : J × Bool ≃ Fin D} {v : ℝ} (hv : Function.Injective (splitAxis E q v)) :
    fullLoops A (P (v,0)) (labels E q v) := by
  let f := labels E q v
  let p := P (v,0)
  let S : Submonoid (Perm (Fin D)) := {
    carrier := {σ | Nonempty (LabeledPolynomialMatrixPath A p p f (f ∘ σ))}
    one_mem' := axis_transport hp h he hv hv
    mul_mem' := by
      rintro σ τ ⟨L⟩ ⟨R⟩
      exact ⟨R.trans (L.relabel τ)⟩ }
  exact generate q hcard S (fun a b hab => swap_loop hp h he hg hM hab (hm a b hab) hv)

#print axioms split_fullLoops
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
