module

public import UniqueCFT.Lattice.Signed.CombinationMinor

/-!
# Uniformity over bounded coefficients on fixed finite lists of probes

Take the sum of absolute values only after expanding the signed
determinant. All scale limits are taken with individual probes fixed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter QFTModel.Ising3D IsingI.BoxHit
open scoped Topology

variable {ν : CriticalState} {k l : ℕ} {n m : ℕ → ℕ}

private theorem combination_limit {W : Fin k → ℕ → ℝ} {a : ℝ}
    (h : ∀ i, Tendsto (W i) atTop (𝓝 0)) :
    Tendsto (fun j => ∑ i, a * W i j) atTop (𝓝 0) := by
  simpa only [mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun i _ => (h i).const_mul a

private theorem combination_bound {a ρ : ℝ} {c u v : Fin k → ℝ}
    (ha : 0 ≤ a) (hc : ∀ i, |c i| ≤ a) (h : ∀ i, |u i / ρ| ≤ v i) :
    |(∑ i, c i * u i) / ρ| ≤ ∑ i, a * v i := by
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_div_assoc, abs_mul]
  exact mul_le_mul (hc i) (h i) (abs_nonneg _) ha

theorem SinhDeterminant.combination (h : SinhDeterminant ν) (p : NormalizationTest)
    {f : Fin k → RealTest} {g : Fin l → RealTest}
    (hf : ∀ i, WindowTest 2 3 (f i)) (hg : ∀ i, WindowTest (1/2) 1 (g i))
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε)
    (hn : Tendsto n atTop atTop) (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) :
    ∀ᶠ j in atTop, ∀ c d : Fin k → ℝ, ∀ e q : Fin l → ℝ,
      (∀ i, |c i| ≤ a) → (∀ i, |d i| ≤ a) → (∀ i, |e i| ≤ b) → (∀ i, |q i| ≤ b) →
      |spinDet ν (sinhSum ν p (n j) f c) (sinhSum ν p (n j) f d)
        (sinhSum ν p (m j) g e) (sinhSum ν p (m j) g q)| ≤
      ε * (density ν (m j) / density ν (n j)) := by
  let ρ := fun j => density ν (m j) / density ν (n j)
  let D := fun i r x y j =>
    spinDet ν (sinhReading ν p (n j) (f i)) (sinhReading ν p (n j) (f r))
      (sinhReading ν p (m j) (g x)) (sinhReading ν p (m j) (g y))
  have hd (i r x y) : Tendsto (fun j => |D i r x y j / ρ j|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (h p _ _ _ _ (hf i) (hf r) (hg x) (hg y) n m hn hm).abs
  have hs : Tendsto (fun j => ∑ i, a * ∑ r, a * ∑ x, b * ∑ y, b * |D i r x y j / ρ j|)
      atTop (𝓝 0) :=
    combination_limit fun i => combination_limit fun r => combination_limit fun x =>
      combination_limit (hd i r x)
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hm.eventually (eventually_gt_atTop 0),
    hs.eventually_le_const hε] with j hj hj' hle
  have hmj : 0 < m j := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hj'
  have hρ : 0 < ρ j := div_pos (density_pos ν hmj) (density_pos ν hj)
  intro c d e q hc hd' he hq
  rw [spinDet_sinhSum ν p hj f c hmj]
  apply (div_le_iff₀ hρ).mp
  rw [← abs_of_pos hρ, ← abs_div]
  refine le_trans ?_ hle
  exact combination_bound ha hc fun i => combination_bound ha hd' fun r =>
    combination_bound hb he fun x => combination_bound hb hq fun _ => le_rfl

end UniqueCFT.Mixing

end
