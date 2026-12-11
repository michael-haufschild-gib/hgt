import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Clifford

/-! # Simultaneous selection of every sign sector -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

omit [DecidableEq I] in
theorem commute_pair {a b c : Op I} (hb : a * b = -(b * a)) (hc : a * c = -(c * a)) :
    Commute a (b * c) := by
  change a * (b * c) = b * c * a
  rw [←mul_assoc,hb,neg_mul,mul_assoc,hc,mul_neg,neg_neg,mul_assoc]

private theorem trace_odd {P D E : Op I} (hp : P * P = 1) (h : P * D = -(D * P))
    (he : Commute P E) : trace (D * E) = 0 := by
  have hc : trace (P * (D * E) * P) = trace (D * E) := by
    rw [trace_mul_cycle,hp,one_mul]
  have hz : P * (D * E) * P = -(D * E) := by
    rw [←mul_assoc P,h,neg_mul,neg_mul,mul_assoc D,he.eq,mul_assoc,mul_assoc,hp,mul_one]
  rw [hz,trace_neg] at hc
  exact (mul_eq_zero.mp (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hc :
    (2:ℂ) * trace (D * E) = 0)).resolve_left two_ne_zero

private theorem select_signs (D P : Fin K → Op I) (y : Fin K → ℝ)
    (hy : ∀ i, y i * y i = 1) (hd : ∀ i, D i * D i = 1) (hp : ∀ i, P i * P i = 1)
    (hflip : ∀ i, P i * D i = -(D i * P i)) (hfix : ∀ i j, i ≠ j → Commute (P i) (D j))
    (hc : ∀ i j, Commute (D i) (D j)) (S : Finset (Fin K)) :
    ∃ E : Op I, trace E = Fintype.card I ∧ (∀ i, Commute (D i) E) ∧
      (∀ i ∈ S, D i * E = y i • E) ∧ ∀ i ∉ S, Commute (P i) E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,trace_one,fun _ => Commute.one_right _,by simp,
      fun _ _ => Commute.one_right _⟩
  | @insert i S hi ih =>
    obtain ⟨E,ht,he,ha,hb⟩ := ih
    let F := 1 + y i • D i
    have hf (j) : Commute (D j) F :=
      (Commute.one_right _).add_right ((hc j i).smul_right _)
    have hsel : D i * F = y i • F := by
      simp only [F,mul_add,mul_one,mul_smul_comm,hd,smul_add,smul_smul,hy,one_smul,add_comm]
    refine ⟨F * E,?_,fun j => (hf j).mul_right (he j),?_,?_⟩
    · rw [show F = 1 + y i • D i from rfl,add_mul,one_mul,smul_mul_assoc,trace_add,
        trace_smul,trace_odd (hp i) (hflip i) (hb i hi),smul_zero,add_zero,ht]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · rw [←mul_assoc,hsel,smul_mul_assoc]
      · rw [(hf j).left_comm,ha j hm,mul_smul_comm]
    · intro j hj
      obtain ⟨hne,hj⟩ := not_or.mp (mt mem_insert.mpr hj)
      exact ((Commute.one_right _).add_right ((hfix j i hne).smul_right _)).mul_right (hb j hj)

/-- Products of corresponding positive and negative generators are
commuting involutions. Flipping one sign leaves all the others fixed. -/
theorem joint_sector {p q : Fin K → Op I} (hp : family p 1) (hq : family q (-1))
    (hc : cross p q) (y : Fin K → ℝ) (hy : ∀ i, y i * y i = 1) :
    ∃ E : Op I, trace E = Fintype.card I ∧
      (∀ i, p i * q i * E = y i • E) ∧ (∀ i, E * (p i * q i) = y i • E) := by
  let D := fun i => p i * q i
  have hd (i) : D i * D i = 1 := by
    unfold D
    rw [mul_assoc,←mul_assoc (q i),hc.symm.anti,neg_mul,mul_assoc (p i),hq.sq]
    simp [hp.sq]
  have hflip (i) : p i * D i = -(D i * p i) := by
    unfold D
    rw [mul_assoc (p i) (q i),hc.symm.anti,mul_neg,neg_neg]
  have hfix (i j) (h : i ≠ j) : Commute (p i) (D j) :=
    commute_pair (hp.anti h) (hc.anti i j)
  have hcomm (i j) : Commute (D i) (D j) := by
    by_cases hij : i=j
    · subst j
      exact Commute.refl _
    exact (hfix i j hij).mul_left (commute_pair (hc.symm.anti i j) (hq.anti hij))
  obtain ⟨E,ht,he,ha,_⟩ := select_signs D p y hy hd hp.sq hflip hfix hcomm univ
  exact ⟨E,ht,fun i => ha i (mem_univ _),fun i => (he i).eq.symm.trans (ha i (mem_univ _))⟩

#print axioms joint_sector
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
