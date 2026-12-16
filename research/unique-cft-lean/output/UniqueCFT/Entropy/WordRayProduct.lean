module

public import UniqueCFT.Entropy.WordRay

/-! Product projections of commuting matrix algebras are minimal in the
join, independently of the multiplicity of their representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {a a' b b' : H →L[ℂ] H} {n : ℕ}

theorem Chart.corner (e : Chart A n) (x : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n) :
    e.unit i j * e.rep x * e.unit k l = x j k • e.unit i l := by
  rw [Chart.unit, Chart.unit, Chart.unit, ← map_mul, ← map_mul, Matrix.single_mul_mul_single,
    one_mul, mul_one, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem Factor.product_ne (ha : Factor A) (hab : Apart A B)
    (ha' : a ∈ A) (hb' : b ∈ B) (hna : a ≠ 0) (hnb : b ≠ 0) : a * b ≠ 0 := by
  intro hz
  obtain ⟨n, _, ⟨e⟩⟩ := ha
  let f : Chart A n := e
  obtain ⟨x, hx⟩ := f.surjective ⟨a, ha'⟩
  have he : f.rep x = a := congrArg (fun y : A.toStarSubalgebra => y.val) hx
  have hn : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    have h₀ : x = 0 := Matrix.ext fun i j => h i j
    exact hna (by rw [← he, h₀, map_zero])
  obtain ⟨i, j, hij⟩ := hn
  have hd (k : Fin n) : f.unit k k * b = 0 := by
    refine ((smul_eq_zero (r := x i j)).mp ?_).resolve_left hij
    rw [← smul_mul_assoc, ← f.corner x k i j k, he, mul_assoc,
      VonNeumannAlgebra.mem_commutant_iff.mp (hab.symm hb') _ (f.unit_mem j k),
      ← mul_assoc, mul_assoc (f.unit k i) a b, hz, mul_zero, zero_mul]
  apply hnb
  calc
    b = (∑ k, f.unit k k) * b := by rw [f.sum_diag, one_mul]
    _ = 0 := by simp only [Finset.sum_mul, hd, Finset.sum_const_zero]

theorem Apart.interchange (hab : Apart A B) (ha' : a' ∈ A) (hb : b ∈ B)
    (a b' : H →L[ℂ] H) : a * b * (a' * b') = a * a' * (b * b') := by
  rw [mul_assoc, ← mul_assoc b, VonNeumannAlgebra.mem_commutant_iff.mp (hab ha') _ hb,
    mul_assoc, ← mul_assoc]

namespace Ray

variable (r : Ray A) (s : Ray B)

theorem product_compress (hab : Apart A B) (ha : a ∈ A) (hb : b ∈ B) :
    r.p * s.p * (a*b) * (r.p * s.p) = (r.coeff a * s.coeff b) • (r.p * s.p) := by
  rw [hab.interchange ha s.mem, hab.interchange r.mem (mul_mem s.mem hb),
    r.compress ha, s.compress hb, smul_mul_assoc, mul_smul_comm, smul_smul]

def product (ha : Factor A) (hab : Apart A B) : Ray (join A B) where
  p := r.p * s.p
  mem := mul_mem (le_join_left _ _ r.mem) (le_join_right _ _ s.mem)
  self := by
    rw [star_mul, r.self, s.self]
    exact VonNeumannAlgebra.mem_commutant_iff.mp (hab r.mem) _ s.mem
  idem := by rw [hab.interchange r.mem s.mem, r.idem, s.idem]
  ne := ha.product_ne hab r.mem s.mem r.ne s.ne
  corner x hx := by
    obtain ⟨n, hn, ⟨e⟩⟩ := ha
    let f : Chart A n := e
    refine ⟨∑ i, ∑ j, r.coeff (f.unit i j) * s.coeff (f.coefficient x i j), ?_⟩
    conv_lhs => rw [← f.reconstruct x]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact r.product_compress s hab (f.unit_mem i j) (f.coefficient_in_partner hab hn hx i j)

theorem product_coeff (hf : Factor A) (hab : Apart A B) (ha : a ∈ A) (hb : b ∈ B) :
    (r.product s hf hab).coeff (a*b) = r.coeff a * s.coeff b := by
  let q := r.product s hf hab
  apply smul_left_injective ℂ q.ne
  refine (q.compress (mul_mem (le_join_left _ _ ha) (le_join_right _ _ hb))).symm.trans ?_
  exact r.product_compress s hab ha hb

end Ray
end UniqueCFT.Entropy.PulseWord.Algebra
end
