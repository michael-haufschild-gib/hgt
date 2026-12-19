import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetGrading

/-!
# Powers that can be read intrinsically

Use only the algebra of the law, the character and the shift.
Modulo shifted changes, the r-th power of the augmentation ideal
is precisely the tail of the coefficient grading from degree r on,
for r at least two. Thus the successive pieces do not require
knowledge of the polynomial coordinates.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

section
variable {B : Type*} [CommRing B] [Algebra k B] (ε : B →ₐ[k] k) (x : B)

/-- The r-th power after quotienting by shifted changes. -/
def depth (r : ℕ) : Submodule k B := (ideal ε)^r ⊔ principal ε x

theorem pow_down (hi : 1 ≤ i) (hij : i ≤ j) : ideal ε ^ j ≤ ideal ε ^ i := by
  have hs : ideal ε * ideal ε ≤ ideal ε := by
    apply Submodule.mul_le.mpr
    intro a ha b _
    change ε (a*b) = 0
    rw [map_mul,show ε a = 0 from ha,zero_mul]
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    have he : j+1=j-1+1+1 := by omega
    rw [he,pow_succ (ideal ε) (j-1+1),pow_succ (ideal ε) (j-1),mul_assoc]
    have hm : ideal ε ^ (j-1) * (ideal ε * ideal ε) ≤ ideal ε ^ (j-1) * ideal ε :=
      Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul ha (hs hb)
    rwa [← pow_succ (ideal ε),show j-1+1=j by omega] at hm

theorem down (hi : 1 ≤ i) (hij : i ≤ j) : depth ε x j ≤ depth ε x i :=
  sup_le ((pow_down ε hi hij).trans le_sup_left) le_sup_right

theorem second_power : ideal ε ^ 2 = square ε := by
  rw [pow_two]
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun a ha b hb => Submodule.subset_span ⟨a,b,ha,hb,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact Submodule.mul_mem_mul (M := ideal ε) (N := ideal ε) ha hb

theorem depth_two (hx : ε x = 0) : depth ε x 2 = square ε := by
  rw [depth,second_power,sup_eq_left.mpr (principal_le hx)]

theorem in_square (hx : ε x = 0) (hi : 2 ≤ i) : depth ε x i ≤ square ε := by
  rw [← depth_two ε x hx]
  exact down ε x (by omega) hi
end
variable {ℓ : Dual k D} {p : D} {V : Submodule k D}
variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hp : ℓ p = 1)

/-- Coefficients below the product degree drop by at least one
filtration step. At an even index, either both factors are odd,
or the smaller even index admits the induction hypothesis. -/
theorem order_drop (r : ℕ) (a : law hd hV hW) (ha : a ∈ ideal (residue hd hV hW hp)^r)
    (i : ℕ) (hi : i < d) (hr : i+1 < r) :
    row k (2*d+2) (2*i+2) a.val ∈ V^i := by
  induction r generalizing i a with
  | zero => omega
  | succ r ih =>
    let ε := residue hd hV hW hp
    have hn : 1 ≤ r := by omega
    rw [pow_succ (ideal ε) r] at ha
    refine Submodule.mul_induction_on ha
      (C := fun y => row k (2*d+2) (2*i+2) y.val ∈ V^i) ?_ ?_
    · intro b hb c hc
      have hb0 : b ∈ ideal ε := by
        have e := pow_down ε (by omega : 1 ≤ 1) hn hb
        rwa [pow_one] at e
      change row k (2*d+2) (2*i+2) (b.val*c.val) ∈ V^i
      rw [row_mul k (by omega)]
      apply Submodule.sum_mem
      rintro ⟨u,v⟩ huv
      have he : u+v=2*i+2 := Finset.mem_antidiagonal.mp huv
      change row k (2*d+2) u b.val * row k (2*d+2) v c.val ∈ V^i
      by_cases hu : u = 0
      · rw [hu,(residue_iff hd hV hW hp b).mp hb0,zero_mul];exact Submodule.zero_mem _
      by_cases hv : v = 0
      · rw [hv,(residue_iff hd hV hW hp c).mp hc,mul_zero];exact Submodule.zero_mem _
      have hcv := low hd hV hW c v (by omega)
      by_cases hu' : u%2=0
      · have hbu := ih b hb (u/2-1) (by omega) (by omega)
        rw [show 2*(u/2-1)+2=u by omega] at hbu
        apply powers hV (by omega : u/2-1+v/2 ≤ i)
        rw [pow_add V];exact Submodule.mul_mem_mul hbu hcv
      · apply powers hV (by omega : u/2+v/2 ≤ i)
        rw [pow_add V]
        exact Submodule.mul_mem_mul (low hd hV hW b u (by omega)) hcv
    · intro b c hb hc
      rw [Subalgebra.coe_add,map_add]
      exact Submodule.add_mem _ hb hc

/-- The pure coefficient associated to a product of i observations
already belongs to the i-th intrinsic power. -/
theorem term_power (hi : i ≤ d) (u : ↥(V^i : Submodule k D)) (hn : 1 ≤ i) :
    term hd hV hW i hi u ∈ ideal (residue hd hV hW hp)^i := by
  let ε := residue hd hV hW hp
  induction i, hn using Nat.le_induction with
  | base => rw [pow_one];exact term_zero hd hV hW hp hi u (by decide)
  | succ i hn ih =>
    obtain ⟨u,hu⟩ := u
    have ht : u ∈ V^i * V := by rw [← pow_succ V];exact hu
    let S := (ideal ε^(i+1)).map (law hd hV hW).val.toLinearMap
    have hs : mon (2*d+2) (2*(i+1)) u ∈ S := by
      refine Submodule.mul_induction_on ht (C := fun w => mon (2*d+2) (2*(i+1)) w ∈ S) ?_ ?_
      · intro a ha b hb
        let x : ↥(V^i : Submodule k D) := ⟨a,ha⟩
        let y : ↥(V^1 : Submodule k D) := ⟨b,by rwa [pow_one]⟩
        have hx := ih (by omega) x
        have hy : term hd hV hW 1 (by omega) y ∈ ideal ε :=
          term_zero hd hV hW hp _ y (by decide)
        have he := Submodule.mul_mem_mul hx hy
        rw [← pow_succ (ideal ε)] at he
        refine ⟨_,he,?_⟩
        change mon (2*d+2) (2*i) a * mon (2*d+2) (2*1) b = _
        rw [mon_mul,show 2*i+2*1=2*(i+1) by omega]
      · intro a b ha hb
        rw [mon_add];exact S.add_mem ha hb
    obtain ⟨y,hy,he⟩ := hs
    have ey : y = term hd hV hW (i+1) hi ⟨u,hu⟩ := Subtype.ext he
    rwa [← ey]

def pieceTerm (a : square (residue hd hV hW hp)) (j : Fin (d-1)) :
    square (residue hd hV hW hp) :=
  ⟨_,term_square hd hV hW hp (i := j.val+2) (by omega) (by omega)
    (part hd hV hW hp j a)⟩

theorem only_piece (a : square (residue hd hV hW hp)) (i j : Fin (d-1)) :
    read hd hV hW hp (pieceTerm hd hV hW hp a j) i =
      if i = j then read hd hV hW hp a i else 0 := by
  split
  next h =>
    subst j
    rw [read_at,read_at]
    apply congrArg
    apply Subtype.ext
    change row k (2*d+2) (2*(i.val+2))
      (mon (2*d+2) (2*(i.val+2)) (part hd hV hW hp i a).val) = _
    rw [row_mon k (by omega),if_pos rfl]
  next h =>
    apply (read_zero hd hV hW hp _ i).mpr
    change row k (2*d+2) (2*(i.val+2))
      (mon (2*d+2) (2*(j.val+2)) (part hd hV hW hp j a).val) ∈ _
    rw [row_mon k (by omega),if_neg (by omega)]
    exact Submodule.zero_mem _

theorem decompose_tail (a : square (residue hd hV hW hp)) (r : ℕ) (hr : 2 ≤ r)
    (h : ∀ i : Fin (d-1), i.val+2 < r → read hd hV hW hp a i = 0) :
    a.val ∈ depth (residue hd hV hW hp) (shift hd hV hW) r := by
  let S := Finset.univ.filter (fun i : Fin (d-1) => r ≤ i.val+2)
  let b := ∑ i ∈ S, pieceTerm hd hV hW hp a i
  have he : read hd hV hW hp b = read hd hV hW hp a := by
    funext i
    change read hd hV hW hp (∑ j ∈ S, pieceTerm hd hV hW hp a j) i = _
    rw [map_sum,Finset.sum_apply]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single_of_mem i hi,only_piece,if_pos rfl]
      intro j _ hj
      rw [only_piece,if_neg (Ne.symm hj)]
    · rw [Finset.sum_eq_zero,h i (by
        simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_le] using hi)]
      intro j hj
      rw [only_piece,if_neg (fun e : i = j => hi (e.symm ▸ hj))]
  have hk : a-b ∈ LinearMap.ker (read hd hV hW hp) := by
    rw [LinearMap.mem_ker,map_sub,he]
    exact sub_self (read hd hV hW hp a)
  rw [read_kernel] at hk
  have hb : b.val ∈ ideal (residue hd hV hW hp)^r := by
    change (square (residue hd hV hW hp)).subtype (∑ i ∈ S, pieceTerm hd hV hW hp a i) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    exact pow_down _ (by omega : 1 ≤ r) (Finset.mem_filter.mp hi).2
      (term_power hd hV hW hp (by omega) (part hd hV hW hp i a) (by omega))
  exact Submodule.mem_sup.mpr ⟨_,hb,a.val-b.val,hk,by rw [add_comm b.val,sub_add_cancel]⟩

theorem depth_iff (a : square (residue hd hV hW hp)) (r : ℕ) (hr : 2 ≤ r) :
    a.val ∈ depth (residue hd hV hW hp) (shift hd hV hW) r ↔
       ∀ i : Fin (d-1), i.val+2 < r → read hd hV hW hp a i = 0 := by
  refine ⟨?_,decompose_tail hd hV hW hp a r hr⟩
  intro ha i hi
  apply (read_zero hd hV hW hp a i).mpr
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp ha
  rw [← he,Subalgebra.coe_add,map_add,show 2*(i.val+2)=2*(i.val+1)+2 by omega]
  exact Submodule.add_mem _ (order_drop hd hV hW hp r b hb (i.val+1) (by omega) hi)
    (((shifted hd hV hW hp c).mp hc).2.2 _ (by omega))

/-- Thus depth d+1 has exactly the baseline of shifted changes. -/
theorem end_depth : depth (residue hd hV hW hp) (shift hd hV hW) (d+1) =
    principal (residue hd hV hW hp) (shift hd hV hW) := by
  apply le_antisymm _ le_sup_right
  intro a ha
  let b : square (residue hd hV hW hp) := ⟨a,
    in_square _ _ (no_residue hd hV hW hp) (by omega : 2 ≤ d+1) ha⟩
  have h := (depth_iff hd hV hW hp b (d+1) (by omega)).mp ha
  have hz : b ∈ LinearMap.ker (read hd hV hW hp) :=
    LinearMap.mem_ker.mpr (funext fun i => h i (by omega))
  rw [read_kernel] at hz
  exact hz

/-- A pure term drops to a deeper level exactly when its coefficient
was already obtainable with one fewer factor. -/
theorem drop_iff (hi : i ≤ d) (hn : 2 ≤ i) (u : ↥(V^i : Submodule k D)) :
    term hd hV hW i hi u ∈ depth (residue hd hV hW hp) (shift hd hV hW) (i+1) ↔
      u.val ∈ V^(i-1) := by
  let a : square (residue hd hV hW hp) := ⟨_,term_square hd hV hW hp hn hi u⟩
  change a.val ∈ _ ↔ _
  rw [depth_iff hd hV hW hp a (i+1) (by omega)]
  constructor
  · intro h
    let j : Fin (d-1) := ⟨i-2,by omega⟩
    have he := (read_zero hd hV hW hp a j).mp (h j (by change i-2+2 < i+1;omega))
    change row k (2*d+2) (2*(i-2+2)) (mon (2*d+2) (2*i) u.val) ∈ V^(i-2+1) at he
    rwa [row_mon k (by omega),if_pos (by omega),show i-2+1=i-1 by omega] at he
  · intro h j _
    apply (read_zero hd hV hW hp a j).mpr
    change row k (2*d+2) (2*(j.val+2)) (mon (2*d+2) (2*i) u.val) ∈ V^(j.val+1)
    rw [row_mon k (by omega)]
    split
    · rwa [show j.val+1=i-1 by omega]
    · exact Submodule.zero_mem _

theorem term_mul (hi : i ≤ d) (hj : j ≤ d) (hij : i+j ≤ d)
    (u : ↥(V^i : Submodule k D)) (v : ↥(V^j : Submodule k D)) :
    term hd hV hW i hi u * term hd hV hW j hj v =
      term hd hV hW (i+j) hij ⟨u.val*v.val,by
        rw [pow_add V];exact Submodule.mul_mem_mul u.property v.property⟩ := by
  apply Subtype.ext
  change mon (2*d+2) (2*i) u.val * mon (2*d+2) (2*j) v.val =
    mon (2*d+2) (2*(i+j)) (u.val*v.val)
  rw [mon_mul,mul_add]

theorem term_cut (hi : i ≤ d) (hj : j ≤ d) (hij : d < i+j)
    (u : ↥(V^i : Submodule k D)) (v : ↥(V^j : Submodule k D)) :
    term hd hV hW i hi u * term hd hV hW j hj v = 0 := by
  apply Subtype.ext
  change mon (2*d+2) (2*i) u.val * mon (2*d+2) (2*j) v.val = 0
  rw [mon_mul,mon_last (by omega)]

end
end HTGeometry.ConstraintRelativity.Detector.Jets
