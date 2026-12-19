import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetMemory

/-!
# Which products survive the common shift?

Modulo the shift of the augmentation ideal, read the even coefficients
in the successive quotients of the powers of V. The quadratic ideal
has zero entries at orders zero and one and a scalar at order two.
At each subsequent even order 2j it realizes every vector in V^j.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}
variable {ℓ : Dual k D} {p : D} {V : Submodule k D}
variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hp : ℓ p = 1)

def coeffLaw (i : ℕ) : law hd hV hW →ₗ[k] D :=
  (row k (2*d+2) i).comp (law hd hV hW).val.toLinearMap

theorem coeffLaw_apply (i : ℕ) (a : law hd hV hW) :
    coeffLaw hd hV hW i a = row k (2*d+2) i a.val := rfl

theorem shifted (a : law hd hV hW) :
    a ∈ principal (residue hd hV hW hp) (shift hd hV hW) ↔
      row k (2*d+2) 0 a.val = 0 ∧ row k (2*d+2) 1 a.val = 0 ∧
        ∀ i < d, row k (2*d+2) (2*i+2) a.val ∈ V^i := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    have he : (LinearMap.mul k (law hd hV hW) (shift hd hV hW) b).val =
        truncatedRoot D (2*d+2) * b.val := rfl
    rw [he,row_shift_zero k (by omega),row_shift k (i := 0) (by omega)]
    refine ⟨rfl,(residue_iff hd hV hW hp b).mp hb,?_⟩
    intro i hi
    rw [row_shift k (i := 2*i+1) (by omega)]
    have hm := low hd hV hW b (2*i+1) (by omega)
    rwa [show (2*i+1)/2 = i by omega] at hm
  · rintro ⟨h0,h1,he⟩
    let f := fun i => if i+1 < 2*d+2 then row k (2*d+2) (i+1) a.val else 0
    have hf : assemble (2*d+2) f ∈ law hd hV hW := by
      intro j hj
      rw [row_assemble k hj]
      unfold f
      split
      next h =>
        by_cases hs : j % 2 = 0
        · have hh : flag V ℓ d j = flag V ℓ d (j+1) := by
            unfold flag
            rw [show (j+1)/2 = j/2 by omega]
            split <;> split <;> first | rfl | omega
          rw [hh]
          exact member hd hV hW a _ h
        · rw [flag_low V ℓ (by omega),show j+1 = 2*(j/2)+2 by omega]
          exact he _ (by omega)
      next => exact (flag V ℓ d j).zero_mem
    let b : law hd hV hW := ⟨_,hf⟩
    refine ⟨b,(residue_iff hd hV hW hp b).mpr ?_,Subtype.ext ?_⟩
    · change row k (2*d+2) 0 (assemble (2*d+2) f) = 0
      rw [row_assemble k (by omega)]
      exact (if_pos (by omega : 0+1 < 2*d+2)).trans h1
    · change truncatedRoot D (2*d+2) * assemble (2*d+2) f = a.val
      apply equal k
      intro j hj
      cases j with
      | zero => rw [row_shift_zero k hj,h0]
      | succ j =>
        rw [row_shift k hj,row_assemble k (by omega)]
        exact if_pos hj

theorem square_row (P : Submodule k D) {n : ℕ} (hn : n ≤ 2*d)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i+j=n → V^(i/2+j/2) ≤ P)
    (a : square (residue hd hV hW hp)) : row k (2*d+2) n a.val.val ∈ P := by
  have he : square (residue hd hV hW hp) ≤ P.comap (coeffLaw hd hV hW n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hu,hv,rfl⟩
    change row k (2*d+2) n (u.val*v.val) ∈ P
    rw [row_mul k (by omega)]
    apply P.sum_mem
    rintro ⟨i,j⟩ hij
    have h : i+j=n := Finset.mem_antidiagonal.mp hij
    change row k (2*d+2) i u.val * row k (2*d+2) j v.val ∈ P
    by_cases hi : i = 0
    · rw [hi,(residue_iff hd hV hW hp u).mp hu,zero_mul];exact P.zero_mem
    by_cases hj : j = 0
    · rw [hj,(residue_iff hd hV hW hp v).mp hv,mul_zero];exact P.zero_mem
    apply hP i j (by omega) (by omega) h
    rw [pow_add V]
    exact Submodule.mul_mem_mul (low hd hV hW u i (by omega)) (low hd hV hW v j (by omega))
  exact he a.property

theorem square_one (a : square (residue hd hV hW hp)) :
    row k (2*d+2) 1 a.val.val = 0 :=
  square_row hd hV hW hp ⊥ (n := 1) (by omega) (by intros;omega) a

theorem square_two (a : square (residue hd hV hW hp)) :
    row k (2*d+2) 2 a.val.val ∈ V^0 := by
  apply square_row hd hV hW hp _ (by omega) _ a
  intro i j hi hj he
  exact powers hV (by omega)

theorem square_even (a : square (residue hd hV hW hp)) (j : ℕ) (hj : j ≤ d) :
    row k (2*d+2) (2*j) a.val.val ∈ V^j := by
  apply square_row hd hV hW hp _ (by omega) _ a
  intro u v hu hv he
  exact powers hV (by omega)

theorem at_order {u : D} (hu : u ∈ V^i) (hi : i ≤ d) :
    mon (2*d+2) (2*i) u ∈ law hd hV hW := by
  apply mon_mem (F := flag V ℓ d)
  apply in_flag hV hW (by omega)
  rwa [show 2*i/2 = i by omega]

def term (i : ℕ) (hi : i ≤ d) (u : ↥(V^i : Submodule k D)) : law hd hV hW :=
  ⟨mon (2*d+2) (2*i) u.val,at_order hd hV hW u.property hi⟩

theorem term_zero (hi : i ≤ d) (u : ↥(V^i : Submodule k D)) (he : 0 < i) :
    residue hd hV hW hp (term hd hV hW i hi u) = 0 := by
  rw [residue_iff]
  change row k (2*d+2) 0 (mon (2*d+2) (2*i) u.val) = 0
  rw [row_mon k (by omega),if_neg (by omega)]

theorem term_square (h : 2 ≤ i) (hi : i ≤ d) (u : ↥(V^i : Submodule k D)) :
    term hd hV hW i hi u ∈ square (residue hd hV hW hp) := by
  obtain ⟨u,hu⟩ := u
  have ht : u ∈ V^(i-1) * V := by rw [← pow_succ V,show i-1+1 = i by omega];exact hu
  let S := (square (residue hd hV hW hp)).map (law hd hV hW).val.toLinearMap
  have hs : mon (2*d+2) (2*i) u ∈ S := by
    refine Submodule.mul_induction_on ht (C := fun w => mon (2*d+2) (2*i) w ∈ S) ?_ ?_
    · intro a ha b hb
      let x : ↥(V^(i-1) : Submodule k D) := ⟨a,ha⟩
      let y : ↥(V^1 : Submodule k D) := ⟨b,by rwa [pow_one]⟩
      have hx := term_zero hd hV hW hp (by omega) x (by omega)
      have hy := term_zero hd hV hW hp (by omega) y (by omega)
      refine ⟨_,Submodule.subset_span ⟨_,_,hx,hy,rfl⟩,?_⟩
      change mon (2*d+2) (2*(i-1)) a * mon (2*d+2) (2*1) b = _
      rw [mon_mul,show 2*(i-1)+2*1=2*i by omega]
    · intro a b ha hb
      rw [mon_add];exact S.add_mem ha hb
  obtain ⟨y,hy,he⟩ := hs
  have ey : y = term hd hV hW i hi ⟨u,hu⟩ := Subtype.ext he
  rwa [← ey]

end
end HTGeometry.ConstraintRelativity.Detector.Jets
