module

public import ConstructiveQFT.OsterwalderSchraderAxiom.LinearGrowth

/-! Pointwise Schwartz decay from the OS II joint-test seminorm. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped BigOperators

private theorem jointWeight_le {d n : ℕ} (x : Config d n) :
    Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ≤
      Real.sqrt (1 + (n : ℝ) * (d + 1)) * (1 + ‖x‖) := by
  have hsum : (∑ i, ∑ j, x i j ^ 2) ≤ (n : ℝ) * (d + 1) * (1 + ‖x‖) ^ 2 := by
    calc
      (∑ i, ∑ j, x i j ^ 2) ≤ ∑ _i : Fin n, ∑ _j : Fin (d + 1), (1 + ‖x‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hij : ‖x i j‖ ≤ ‖x‖ := (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)
        rw [← sq_abs (x i j), ← Real.norm_eq_abs]
        gcongr
        linarith
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hunit : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  calc
    Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2)
        ≤ Real.sqrt ((1 + (n : ℝ) * (d + 1)) * (1 + ‖x‖) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [add_mul, one_mul]
          exact add_le_add hunit hsum
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private def growthValues {d n : ℕ} (p : ℕ) (F : Test d n) : Set ℝ :=
  {v : ℝ | ∃ (x : Config d n) (k : ℕ), k ≤ p ∧
      ∃ dir : Fin k → Fin n × Fin (d + 1),
        v = Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p *
          ‖iteratedFDeriv ℝ k (F : Config d n → ℂ) x
            (fun a => Pi.single (dir a).1 (Pi.single (dir a).2 1))‖}

private theorem orderZero_mem_growthValues {d n : ℕ} (p : ℕ) (F : Test d n)
    (x : Config d n) :
    Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p * ‖F x‖ ∈ growthValues p F :=
  ⟨x, 0, Nat.zero_le p, Fin.elim0, by rw [iteratedFDeriv_zero_apply]⟩

private theorem growthValues_le_schwartzSeminorm {d n : ℕ} (p : ℕ) (F : Test d n) :
    Real.sqrt (1 + (n : ℝ) * (d + 1)) ^ p *
      (2 ^ p * (Finset.Iic (p, p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F) ∈
        upperBounds (growthValues p F) := by
  classical
  let C := Real.sqrt (1 + (n : ℝ) * (d + 1))
  let B := 2 ^ p * (Finset.Iic (p, p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F
  rintro v ⟨x, k, hk, dir, rfl⟩
  let D := iteratedFDeriv ℝ k (F : Config d n → ℂ) x
  let e : Fin k → Config d n := fun a => Pi.single (dir a).1 (Pi.single (dir a).2 1)
  have hD : ‖D e‖ ≤ ‖D‖ := by
    simpa using (D.le_opNorm_mul_prod_of_le (m := e) (b := fun _ => 1) fun a => by
      simp [e, Pi.norm_single])
  have hSchwartz : (1 + ‖x‖) ^ p * ‖D‖ ≤ B :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (p, p)) le_rfl hk F x
  change Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p * ‖D e‖ ≤ C ^ p * B
  calc
    _ ≤ (C * (1 + ‖x‖)) ^ p * ‖D‖ := by
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (jointWeight_le x) p) hD
        (norm_nonneg _) (by positivity)
    _ = C ^ p * ((1 + ‖x‖) ^ p * ‖D‖) := by rw [mul_pow, mul_assoc]
    _ ≤ C ^ p * B := mul_le_mul_of_nonneg_left hSchwartz (by positivity)

/-- The usual Schwartz seminorms through weight and derivative order `p` control the OS
seminorm. -/
theorem growthSeminorm_le_schwartzSeminorm {d n : ℕ} (p : ℕ) (F : Test d n) :
    growthSeminorm p F ≤ Real.sqrt (1 + (n : ℝ) * (d + 1)) ^ p *
      (2 ^ p * (Finset.Iic (p, p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F) := by
  change sSup (growthValues p F) ≤ _
  exact csSup_le ⟨_, orderZero_mem_growthValues p F 0⟩ (growthValues_le_schwartzSeminorm p F)

/-- The order-zero term in the OS seminorm bounds every weighted test value. -/
theorem weighted_norm_le_growthSeminorm {d n : ℕ} (p : ℕ) (F : Test d n)
    (x : Config d n) :
    Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p * ‖F x‖ ≤ growthSeminorm p F := by
  change _ ≤ sSup (growthValues p F)
  exact le_csSup ⟨_, growthValues_le_schwartzSeminorm p F⟩ (orderZero_mem_growthValues p F x)

/-- At order `n * s`, the joint seminorm gives a product decay bound with exponent `s`
at each insertion. -/
theorem norm_le_growthSeminorm_mul_prod_decay {d n : ℕ} (s : ℕ) (F : Test d n)
    (x : Config d n) :
    ‖F x‖ ≤ growthSeminorm (n * s) F *
      ∏ i, (Real.sqrt (1 + ∑ j, x i j ^ 2) ^ s)⁻¹ := by
  let a : Fin n → ℝ := fun i => Real.sqrt (1 + ∑ j, x i j ^ 2) ^ s
  let W := Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2)
  have hnonneg (i : Fin n) : 0 ≤ ∑ j, x i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < ∏ i, a i := Finset.prod_pos fun i _ => by
    dsimp [a]
    exact pow_pos (Real.sqrt_pos.2 (by linarith [hnonneg i])) _
  have hprod : (∏ i, a i) ≤ W ^ (n * s) := by
    calc
      (∏ i, a i) ≤ ∏ _i : Fin n, W ^ s := by
        apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _)
        intro i _
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ s
        apply Real.sqrt_le_sqrt
        gcongr
        exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i)
      _ = W ^ (n * s) := by simp [← pow_mul, Nat.mul_comm s n]
  change ‖F x‖ ≤ growthSeminorm (n * s) F * ∏ i, (a i)⁻¹
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
    (weighted_norm_le_growthSeminorm (n * s) F x)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
