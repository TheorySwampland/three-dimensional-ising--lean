module

public import NonGaussianQFT.Sliding.Plane

/-! Reflection positivity of transverse sums and comparison with two axial scales. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- Sum of all pair correlations between a finite patch and its normal translate. -/
def total (ν : CriticalState) (S : Finset (ℤ × ℤ)) (n : ℕ) : ℝ :=
  ∑ p ∈ S, ∑ q ∈ S, slice ν (q - p) n

private theorem ray_point (ν : CriticalState) (p q : ℤ × ℤ) (k n : ℕ) :
    (along 0).ray ν (point k p) (point k q) n = slice ν (q - p) (k+n) := by
  change spinCorrelation ν (point k q - reflectSite 0 (point k p) +
      ((2:ℤ)*n) • axis 0) = spinCorrelation ν (point (2*((k+n : ℕ) : ℤ)) (q - p))
  congr 1
  funext i
  fin_cases i <;> simp [reflectSite, axis_ne]
  ring

/-- The drop of a patch correlation decreases with reflection depth. The two
patches must carry the same transverse weights for this conclusion. -/
theorem total_dec_le (ν : CriticalState) (S : Finset (ℤ × ℤ))
    {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) : dec (total ν S) n ≤ dec (total ν S) k := by
  let d := along 0
  have hp (p : ℤ × ℤ) : 0 < d.depth (point k p) := by
    change 0 < 2 * (k : ℤ)
    omega
  let A (i : ℕ) := Observable.sum S (fun p => d.path (point k p) (hp p) i)
  let a (l : ℕ) := total ν S (k+l)
  have h (i j l : ℕ) (he : i+j = 2*l) : Observable.pair ν (A i) (A j) = a l := by
    unfold A a total
    rw [Observable.pair_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [d.pair_path ν (hp p) (hp q) i j l he]
    exact ray_point ν p q k l
  have ham := dec_antitone (reflected_drops h).1
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := ham (Nat.zero_le u)
  simp only [a, dec, Nat.add_zero, ← Nat.add_assoc] at hh
  exact hh

/-- Sum an upper bound for the initial drop over a later interval. -/
private theorem total_interval (ν : CriticalState) (S : Finset (ℤ × ℤ))
    {k m n : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : m ≤ n)
    {B : ℝ} (hB : 0 ≤ B) (hb : dec (total ν S) k ≤ B) :
    total ν S m - total ν S n ≤ (n : ℝ) * B := by
  induction n, hn using Nat.le_induction with
  | base => rw [sub_self]; positivity
  | succ n hn ih =>
    have he := (total_dec_le ν S hk (hm.trans hn)).trans hb
    unfold dec at he
    rw [Nat.cast_succ]
    linarith only [ih, he]

/-- If each finite transverse sum of derivatives is at most `B`, summing over
the first patch gives an estimate with exactly one area factor. -/
theorem total_dec_bound (ν : CriticalState) (S : Finset (ℤ × ℤ)) (k : ℕ)
    {B : ℝ} (hb : ∀ T : Finset (ℤ × ℤ), (∑ z ∈ T, dec (slice ν z) k) ≤ B) :
    dec (total ν S) k ≤ S.card * B := by
  unfold dec total
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ (show (∑ _p ∈ S, B) ≤ S.card * B by simp)
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h := hb (S.map (Equiv.subRight p).toEmbedding)
  rw [Finset.sum_map] at h
  exact h

/-- A transverse square with integer side length `t`. -/
def patch (t : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (t : ℤ) ×ˢ Finset.Icc 1 (t : ℤ)

theorem patch_card (t : ℕ) : (patch t).card = t^2 := by
  have hi : (Finset.Icc 1 (t : ℤ)).card = t := by rw [Int.card_Icc]; omega
  rw [patch, Finset.card_product, hi, sq]

/-- At separation `2t` the taxicab distance of each pair is at most `4t`.
At separation `8t` the maximum coordinate has reached `8t`. -/
theorem patch_comparison {ν : CriticalState} (m : SelectionMMS ν) (t : ℕ) :
    (t : ℝ)^4 * (axialCorrelation ν (4*t) - axialCorrelation ν (8*t)) ≤
      total ν (patch t) t - total ν (patch t) (4*t) := by
  let S := patch t
  have hpair (p : ℤ × ℤ) (hp : p ∈ S) (q : ℤ × ℤ) (hq : q ∈ S) :
      axialCorrelation ν (4*t) - axialCorrelation ν (8*t) ≤
        slice ν (q-p) t - slice ν (q-p) (4*t) := by
    apply sub_le_sub
    · refine (m.antitone ?_).trans (m.lower (point (2*t) (q-p)))
      simp only [S, patch, Finset.mem_product, Finset.mem_Icc] at hp hq
      simp only [Fin.sum_univ_three, point_zero, point_one, point_two, Prod.fst_sub, Prod.snd_sub]
      omega
    · refine (m.upper _).trans (m.antitone (le_trans ?_ (point_radius _ _)))
      omega
  unfold total
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _p ∈ S, ∑ _q ∈ S,
        (axialCorrelation ν (4*t) - axialCorrelation ν (8*t)) := by
      simp [S, patch_card]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun q hq => hpair p hp q hq

/-- A derivative bound in the patch at one height controls the axial change
at any larger scale. The two area factors in the comparison cancel. -/
theorem axial_change {ν : CriticalState} (m : SelectionMMS ν)
    {k t : ℕ} (hk : 0 < k) (ht : k ≤ t)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ S : Finset (ℤ × ℤ), (∑ z ∈ S, dec (slice ν z) k) ≤ B) :
    (t : ℝ) * (axialCorrelation ν (4*t) - axialCorrelation ν (8*t)) ≤ 4 * B := by
  have h := (patch_comparison m t).trans
    (total_interval ν (patch t) hk ht (by omega : t ≤ 4*t)
      (mul_nonneg (Nat.cast_nonneg _) hB) (total_dec_bound ν _ k hb))
  rw [patch_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (hk.trans_le ht)
  apply le_of_mul_le_mul_left _ (pow_pos ht' 3)
  linarith only [h]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
