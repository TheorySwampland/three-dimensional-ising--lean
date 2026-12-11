module

public import NonGaussianQFT.Energy.Covariance

/-! Smoothing by a symmetric lattice cube. The averaging operator is a
composition of three line averages. Each first difference telescopes to
the difference of the two end faces. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Average over the `2*b + 1` consecutive shifts from `-b` to `b` on axis `i`. -/
def lineAvg (i : Fin 3) (b : ℕ) (u : Profile) : Profile :=
  ((↑(2 * b + 1 : ℕ) : ℝ))⁻¹ • ∑ k ∈ Finset.range (2 * b + 1),
    shift (Pi.single i ((k : ℤ) - b)) u

/-- Uniform mean of the translates of `u` by the lattice cube of radius `b`. -/
def avg (b : ℕ) (u : Profile) : Profile :=
  lineAvg 0 b (lineAvg 1 b (lineAvg 2 b u))

private theorem lineAvg_sub (i : Fin 3) (b : ℕ) (u v : Profile) :
    lineAvg i b (u - v) = lineAvg i b u - lineAvg i b v := by
  simp only [lineAvg, map_sub, Finset.sum_sub_distrib, smul_sub]

private theorem shift_lineAvg (z : Site) (i : Fin 3) (b : ℕ) (u : Profile) :
    shift z (lineAvg i b u) = lineAvg i b (shift z u) := by
  simp only [lineAvg, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => shift_comm _ _ _

theorem lineAvg_comm (i j : Fin 3) (b : ℕ) (u : Profile) :
    lineAvg i b (lineAvg j b u) = lineAvg j b (lineAvg i b u) := by
  simp only [lineAvg, map_smul, map_sum, ← Finset.smul_sum]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => shift_comm _ _ _

private theorem dot_double_le (u v : Profile) :
    2 * dot u v ≤ dot u u + dot v v := by
  have h := dot_nonneg (u - v)
  simp only [map_sub, LinearMap.sub_apply, dot_symm v u] at h
  linarith

private theorem dot_add_le (u v : Profile) :
    dot (u + v) (u + v) ≤ 2 * (dot u u + dot v v) := by
  simp only [map_add, LinearMap.add_apply, dot_symm v u]
  linarith [dot_double_le u v]

private theorem dot_sub_le (u v : Profile) :
    dot (u - v) (u - v) ≤ 2 * (dot u u + dot v v) := by
  simpa only [sub_eq_add_neg, map_neg, LinearMap.neg_apply, neg_neg] using dot_add_le u (-v)

private theorem dot_smul (a : ℝ) (u : Profile) :
    dot (a • u) (a • u) = a ^ 2 * dot u u := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A uniform bound on squared lengths also bounds the squared length of
the sum, with the square of the number of terms. -/
private theorem dot_sum_le (n : ℕ) (F : ℕ → Profile) {C : ℝ}
    (hF : ∀ k ∈ Finset.range n, dot (F k) (F k) ≤ C) :
    dot (∑ k ∈ Finset.range n, F k) (∑ k ∈ Finset.range n, F k) ≤ (n : ℝ) ^ 2 * C := by
  simp only [map_sum, LinearMap.sum_apply]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, ∑ _j ∈ Finset.range n, C := by
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
      linarith only [dot_double_le (F j) (F k), hF k hk, hF j hj]
    _ = _ := by simp [sq, mul_assoc]

private theorem dot_mean_le (n : ℕ) (hn : 0 < n) (F : ℕ → Profile) {C : ℝ}
    (hF : ∀ k ∈ Finset.range n, dot (F k) (F k) ≤ C) :
    dot ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, F k)
      ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, F k) ≤ C := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dot_smul, inv_pow, inv_mul_le_iff₀ (by positivity)]
  exact dot_sum_le n F hF

private theorem dot_lineAvg_le (i : Fin 3) (b : ℕ) (u : Profile) :
    dot (lineAvg i b u) (lineAvg i b u) ≤ dot u u :=
  dot_mean_le (2 * b + 1) (by omega) _ fun _ _ => (dot_shift _ _ _).le

theorem dot_avg_le (b : ℕ) (u : Profile) : dot (avg b u) (avg b u) ≤ dot u u :=
  (dot_lineAvg_le 0 b _).trans ((dot_lineAvg_le 1 b _).trans (dot_lineAvg_le 2 b _))

/-- The sum of the translated one-step differences along an interval cancels
except at its two endpoints. -/
private theorem sum_line_step (i : Fin 3) (a : ℤ) (n : ℕ) (u : Profile) :
    (∑ k ∈ Finset.range n, shift (Pi.single i ((k : ℤ) - a))
        (shift (Pi.single i 1) u - u)) =
      shift (Pi.single i ((n : ℤ) - a)) u - shift (Pi.single i ((0 : ℤ) - a)) u := by
  let F := fun k : ℕ => shift (Pi.single i ((k : ℤ) - a)) u
  change _ = F n - F 0
  rw [← Finset.sum_range_sub F n]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℤ) - a + 1 = ((k + 1 : ℕ) : ℤ) - a := by omega
  rw [map_sub, ← shift_add, ← Pi.single_add, hk]

/-- The first difference of the line average only sees the two end sites. -/
private theorem lineAvg_step_le (i : Fin 3) (b : ℕ) (u : Profile) :
    let v := lineAvg i b u
    (b : ℝ)^2 * dot (shift (Pi.single i 1) v - v) (shift (Pi.single i 1) v - v) ≤
      4 * dot u u := by
  dsimp only
  rw [shift_lineAvg, ← lineAvg_sub, lineAvg, sum_line_step, dot_smul]
  let n := 2 * b + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hb : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show b ≤ n by unfold n; omega)
  have hratio : (b : ℝ)^2 * (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity : 0 < (n : ℝ)^2)]
    exact pow_le_pow_left₀ (by positivity) hb _
  rw [← mul_assoc]
  refine (mul_le_of_le_one_left (dot_nonneg _) hratio).trans ?_
  refine (dot_sub_le _ _).trans ?_
  rw [dot_shift, dot_shift]
  exact le_of_eq (by ring)

private theorem avg_as_lineAvg (i : Fin 3) (b : ℕ) (u : Profile) :
    ∃ v : Profile, avg b u = lineAvg i b v ∧ dot v v ≤ dot u u := by
  have hc (j k : Fin 3) : dot (lineAvg j b (lineAvg k b u)) (lineAvg j b (lineAvg k b u)) ≤
      dot u u := (dot_lineAvg_le j b _).trans (dot_lineAvg_le k b _)
  unfold avg
  fin_cases i
  · exact ⟨_, rfl, hc 1 2⟩
  · exact ⟨_, lineAvg_comm 0 1 b _, hc 0 2⟩
  · refine ⟨_, ?_, hc 0 1⟩
    rw [lineAvg_comm 1 2, lineAvg_comm 0 2]
    rfl

/-- Smoothing on the scale of the cost gives a uniform squared-length bound. -/
theorem cost_avg_le (b : ℕ) (u : Profile) : cost b (avg b u) ≤ 13 * dot u u := by
  unfold cost gradientSq
  rw [Finset.mul_sum]
  have hstep (i : Fin 3) :
      (b : ℝ)^2 * dot (shift (Pi.single i 1) (avg b u) - avg b u)
        (shift (Pi.single i 1) (avg b u) - avg b u) ≤ 4 * dot u u := by
    obtain ⟨v, hv, hdot⟩ := avg_as_lineAvg i b u
    rw [hv]
    exact (lineAvg_step_le i b v).trans (mul_le_mul_of_nonneg_left hdot (by norm_num))
  refine (add_le_add (dot_avg_le b u) (Finset.sum_le_sum fun i _ => hstep i)).trans ?_
  simp
  linarith

private theorem dot_step_le_gradientSq (i : Fin 3) (u : Profile) :
    dot (shift (Pi.single i 1) u - u) (shift (Pi.single i 1) u - u) ≤ gradientSq u :=
  Finset.single_le_sum (f := fun j : Fin 3 =>
    dot (shift (Pi.single j 1) u - u) (shift (Pi.single j 1) u - u))
    (fun _ _ => dot_nonneg _) (Finset.mem_univ i)

/-- A displacement by an integer number of steps costs at most the squared
distance times the total one-step gradient. -/
private theorem dot_line_shift_le (i : Fin 3) (k : ℤ) (u : Profile) :
    dot (u - shift (Pi.single i k) u) (u - shift (Pi.single i k) u) ≤
      (k.natAbs : ℝ)^2 * gradientSq u := by
  have hp (n : ℕ) :
      dot (shift (Pi.single i (n : ℤ)) u - u) (shift (Pi.single i (n : ℤ)) u - u) ≤
        (n : ℝ)^2 * gradientSq u := by
    let F := fun j : ℕ => shift (Pi.single i ((j : ℤ) - 0)) (shift (Pi.single i 1) u - u)
    have hsum : (∑ j ∈ Finset.range n, F j) = shift (Pi.single i (n : ℤ)) u - u := by
      simpa [F] using sum_line_step i 0 n u
    rw [← hsum]
    apply dot_sum_le
    intro j _
    exact (dot_shift _ _ _).le.trans (dot_step_le_gradientSq i u)
  by_cases hk : 0 ≤ k
  · have he : u - shift (Pi.single i k) u = -(shift (Pi.single i (k.natAbs : ℤ)) u - u) := by
      simp [abs_of_nonneg hk]
    simp only [he, map_neg, LinearMap.neg_apply, neg_neg]
    exact hp _
  · have he : u - shift (Pi.single i k) u =
        shift (Pi.single i k) (shift (Pi.single i (k.natAbs : ℤ)) u - u) := by
      rw [map_sub, ← shift_add, ← Pi.single_add, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hk)]
      simp
    rw [he, dot_shift]
    exact hp _

private theorem dot_sub_lineAvg_le (i : Fin 3) (b : ℕ) (u : Profile) :
    dot (u - lineAvg i b u) (u - lineAvg i b u) ≤ (b : ℝ)^2 * gradientSq u := by
  let n := 2 * b + 1
  have hn : 0 < n := by unfold n; omega
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : u - lineAvg i b u =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (u - shift (Pi.single i ((k : ℤ) - b)) u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp.ne']
    rfl
  rw [he]
  refine dot_mean_le n hn _ ?_
  intro k hk
  have hk' : k < 2 * b + 1 := Finset.mem_range.mp hk
  have hlen : (((k : ℤ) - b).natAbs : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show ((k : ℤ) - b).natAbs ≤ b by omega)
  exact (dot_line_shift_le i _ u).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hlen _) (gradientSq_nonneg _))

/-- Insert one more line average, charging its error on the original profile
and contracting the error from the other coordinates. -/
private theorem dot_sub_lineAvg_step (i : Fin 3) (b : ℕ) (u v : Profile) :
    dot (u - lineAvg i b v) (u - lineAvg i b v) ≤
      2 * ((b : ℝ)^2 * gradientSq u + dot (u - v) (u - v)) := by
  have he : u - lineAvg i b v = (u - lineAvg i b u) + lineAvg i b (u - v) := by
    rw [lineAvg_sub]
    abel
  rw [he]
  exact (dot_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (dot_sub_lineAvg_le i b u) (dot_lineAvg_le i b (u - v))) (by norm_num))

private theorem dot_sub_avg_le (b : ℕ) (u : Profile) :
    dot (u - avg b u) (u - avg b u) ≤ 10 * (b : ℝ)^2 * gradientSq u := by
  unfold avg
  linarith only [dot_sub_lineAvg_step 0 b u (lineAvg 1 b (lineAvg 2 b u)),
    dot_sub_lineAvg_step 1 b u (lineAvg 2 b u), dot_sub_lineAvg_le 2 b u]

private theorem gradientSq_sub_avg_le (b : ℕ) (u : Profile) :
    gradientSq (u - avg b u) ≤ 4 * gradientSq u := by
  unfold gradientSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let z : Site := Pi.single i 1
  have he : shift z (u - avg b u) - (u - avg b u) =
      (shift z u - u) - avg b (shift z u - u) := by
    simp only [avg, map_sub, shift_lineAvg, lineAvg_sub]
    abel
  rw [he]
  refine (dot_sub_le _ _).trans ?_
  linarith only [dot_avg_le b (shift z u - u)]

/-- The error of cube averaging is small when tested on a larger scale.
The undivided inequality holds even at a zero scale. -/
theorem cost_sub_avg_le (b t : ℕ) (v : Profile) :
    (t : ℝ)^2 * cost b (v - avg b v) ≤ 14 * (b : ℝ)^2 * cost t v := by
  unfold cost
  calc
    _ ≤ (t : ℝ)^2 * (10 * (b : ℝ)^2 * gradientSq v + (b : ℝ)^2 * (4 * gradientSq v)) :=
      mul_le_mul_of_nonneg_left (add_le_add (dot_sub_avg_le b v)
        (mul_le_mul_of_nonneg_left (gradientSq_sub_avg_le b v) (sq_nonneg _))) (sq_nonneg _)
    _ = 14 * (b : ℝ)^2 * ((t : ℝ)^2 * gradientSq v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (dot_nonneg _)) (by positivity)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
