import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseReconstruction

/-!
# Detection of a response by one-site and two-site inputs

No symmetry or convention about the probe has to be added to a
silent analytic phase response. Its entries on binary inputs of size
at most two determine the whole response. In a channel silent on both
sites separately, scaling a pair scales the answer by the product.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase.Response

open Quadratic Intrinsic

variable {E : Type*} [Fintype E] {q r : (E → ℂ) → (E → ℂ) → E → ℂ}

theorem subtract (h : Response q) (g : Response r) : Response (fun x y => q x y - r x y) := by
  refine ⟨fun y => (h.input y).sub (g.input y),?_,?_⟩
  · intro x y z
    rw [h.probe,g.probe]
    abel
  intro u p x y
  rw [h.rotate u p,g.rotate u p,smul_sub]

theorem scale_pair (h : Response q) (s : ∀ y, q 0 y = 0) (a b y : E → ℂ) (i : E)
    (u : q a y i = 0) (v : q b y i = 0) (c d : ℂ) :
    q (c • a + d • b) y i = (c * d) * q (a+b) y i := by
  obtain ⟨B,w⟩ := h.decomposes y
  have e (z : E → ℂ) : q z y = B z z := by simpa only [s,sub_zero] using w z
  rw [e] at u v
  simp only [e,map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,v]
  ring

/-- Vanishing of a single entry on all unordered pairs, including
repetitions, forces it on the entire space. -/
theorem zero_entry (h : Response q) (s : ∀ y, q 0 y = 0) (y : E → ℂ) (i : E)
    (v : ∀ a b : E, q (indicator {a,b}) y i = 0) (x : E → ℂ) : q x y i = 0 := by
  obtain ⟨B,w⟩ := h.decomposes y
  have e (z : E → ℂ) : q z y = B z z := by simpa only [s,sub_zero] using w z
  have single (a : E) : B (indicator {a}) (indicator {a}) i = 0 := by
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton a),e] using v a a
  let k (u t : E → ℂ) := B u t i + B t u i
  have pair (a b : E) : k (indicator {a}) (indicator {b}) = 0 := by
    by_cases n : a = b
    · subst b
      simp only [k,single,add_zero]
    have p := v a b
    rw [← FitsTable.two_sites n,e] at p
    simp only [map_add,_root_.add_apply,Pi.add_apply,single,zero_add,add_zero] at p
    exact (add_comm _ _).trans p
  have expand (z : E → ℂ) (sites : ∀ a, k (indicator {a}) z = 0) (t : E → ℂ) : k t z = 0 := by
    rw [← probe_sum t]
    apply sum_induction (fun a => t a • indicator {a}) (fun u => k u z = 0)
    · intro a b ha hb
      have m : k (a+b) z = k a z + k b z := by
        simp only [k,map_add,_root_.add_apply,Pi.add_apply]
        abel
      rw [m,ha,hb,add_zero]
    · simp [k]
    intro a _
    have l : k (t a • indicator {a}) z = t a * k (indicator {a}) z := by
      simp only [k,map_smul,_root_.smul_apply,Pi.smul_apply,smul_eq_mul,mul_add]
    rw [l,sites,mul_zero]
  have z : k x x = 0 := by
    refine expand x (fun a => ?_) x
    have t := expand (indicator {a}) (fun b => pair b a) x
    exact (add_comm _ _).trans t
  rw [e]
  exact (mul_eq_zero.mp ((two_mul (B x x i)).trans z)).resolve_left two_ne_zero

theorem determined (h : Response q) (g : Response r)
    (s : ∀ y, q 0 y = 0) (t : ∀ y, r 0 y = 0)
    (same : ∀ (a b i j : E), q (indicator {a,b}) (indicator {j}) i =
      r (indicator {a,b}) (indicator {j}) i) : q = r := by
  have sites (x : E → ℂ) (j : E) : q x (indicator {j}) = r x (indicator {j}) := by
    funext i
    exact sub_eq_zero.mp ((h.subtract g).zero_entry (fun y => by rw [s,t,sub_zero])
      _ i (fun a b => sub_eq_zero.mpr (same a b i j)) x)
  funext x y
  rw [← probe_sum y]
  apply sum_induction (fun i => y i • indicator {i}) (fun w => q x w = r x w)
  · intro u v hu hv
    rw [h.probe,g.probe,hu,hv]
  · rw [h.probe_zero,g.probe_zero]
  intro i _
  rw [h.conjugates s,g.conjugates t,sites]

#print axioms scale_pair
#print axioms zero_entry
#print axioms determined

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase.Response
