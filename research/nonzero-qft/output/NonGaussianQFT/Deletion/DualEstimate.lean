module

public import NonGaussianQFT.Energy.Form
public import NonGaussianQFT.Energy.Covariance

/-! On a fixed finite set, entrywise convergence to the spin covariance
controls all trial values uniformly, even when the trial varies with the graph. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter
open scoped Topology

/-- The two sums of a kernel supported on a smaller square are unchanged
when taken over a larger finite square. -/
theorem sum_pair_subset {D K : Finset Site} (hDK : D ⊆ K) (F : Site → Site → ℝ)
    (hF : ∀ x y, x ∉ D ∨ y ∉ D → F x y = 0) :
    (∑ x ∈ D, ∑ y ∈ D, F x y) = ∑ x ∈ K, ∑ y ∈ K, F x y := by
  calc
    _ = ∑ x ∈ D, ∑ y ∈ K, F x y := Finset.sum_congr rfl fun x _ =>
      Finset.sum_subset hDK fun y _ hy => hF x y (.inr hy)
    _ = _ := Finset.sum_subset hDK fun x _ hx =>
      Finset.sum_eq_zero fun y _ => hF x y (.inl hx)

private def kernelError (ν : CriticalState) (K : Finset Site) (Q : Site → Site → ℝ) : ℝ :=
  ∑ x ∈ K, ∑ y ∈ K, |spinCorrelation ν (y - x) - Q x y| *
    (energy ν (Finsupp.single x 1) + energy ν (Finsupp.single y 1))

namespace HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

private theorem abs_mul_le_cov (w : Profile) (x y : Site) :
    |w x * w y| ≤ (energy ν (Finsupp.single x 1) +
      energy ν (Finsupp.single y 1)) * cov ν w w := by
  have hs (z : Site) : w z ^ 2 ≤ cov ν w w * energy ν (Finsupp.single z 1) := by
    have hz := h.dot_sq_le w (Finsupp.single z 1)
    rw [dot_symm] at hz
    simpa [dot_eq, Finsupp.support_single] using hz
  have ht := two_mul_le_add_sq |w x| |w y|
  rw [sq_abs, sq_abs] at ht
  rw [abs_mul]
  nlinarith only [ht, hs x, hs y, sq_nonneg (w x), sq_nonneg (w y)]

/-- An entrywise error bound relative to the full covariance form. The trial
coefficients themselves need no prior uniform bound. -/
private theorem relative_kernel_bound (K : Finset Site) (Q : Site → Site → ℝ)
    {w : Profile} (hw : w.support ⊆ K) :
    (1 - kernelError ν K Q) * cov ν w w ≤ ∑ x ∈ K, ∑ y ∈ K, w x * w y * Q x y := by
  have hsum : cov ν w w =
      ∑ x ∈ K, ∑ y ∈ K, w x * w y * spinCorrelation ν (y - x) := by
    rw [cov_eq]
    apply sum_pair_subset hw
    intro x y ho
    rcases ho with hx | hy
    · simp [Finsupp.notMem_support_iff.mp hx]
    · simp [Finsupp.notMem_support_iff.mp hy]
  have hdiff : cov ν w w - (∑ x ∈ K, ∑ y ∈ K, w x * w y * Q x y) ≤
      kernelError ν K Q * cov ν w w := by
    conv_lhs => rw [hsum]
    simp only [kernelError, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm |w x * w y|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.abs_mul_le_cov w x y) (abs_nonneg _)
  linarith only [hdiff]

/-- A common lower bound on full-lattice variances passes to any common
upper bound on the approximating variances, provided the varying trials
remain supported in a fixed finite set. -/
theorem le_of_local_covariances {ι : Type*} {l : Filter ι} [l.NeBot]
    (Q : ι → Site → Site → ℝ)
    (hQ : ∀ x y, Tendsto (fun i => Q i x y) l (𝓝 (spinCorrelation ν (y - x))))
    (K : Finset Site) (A B : ℝ)
    (hext : ∀ᶠ i in l, ∃ w : Profile, w.support ⊆ K ∧ A ≤ cov ν w w ∧
      (∑ x ∈ K, ∑ y ∈ K, w x * w y * Q i x y) ≤ B) :
    A ≤ B := by
  have herr (x y : Site) : Tendsto
      (fun i => |spinCorrelation ν (y - x) - Q i x y| *
        (energy ν (Finsupp.single x 1) + energy ν (Finsupp.single y 1))) l (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((tendsto_const_nhds (x := spinCorrelation ν (y - x))).sub (hQ x y)).abs.mul_const
        (energy ν (Finsupp.single x 1) + energy ν (Finsupp.single y 1))
  have hzero : Tendsto (fun i => kernelError ν K (Q i)) l (𝓝 0) := by
    simpa only [kernelError, Finset.sum_const_zero] using
      tendsto_finsetSum K (fun x _ => tendsto_finsetSum K (fun y _ => herr x y))
  have hlim : Tendsto (fun i => (1 - kernelError ν K (Q i)) * A)
      l (𝓝 A) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const A
  apply le_of_tendsto hlim
  filter_upwards [hext, hzero.eventually_le_const zero_lt_one] with i hi he
  obtain ⟨w, hw, hd, hv⟩ := hi
  exact (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he)).trans
    ((h.relative_kernel_bound K (Q i) hw).trans hv)

/-- Local extensions whose support remains in one fixed finite set pass a
variance bound to the limiting variational energy. They may depend on the
approximating graph and need only preserve the pairing with the potential. -/
theorem le_of_local_extensions {ι : Type*} {l : Filter ι} [l.NeBot]
    (Q : ι → Site → Site → ℝ)
    (hQ : ∀ x y, Tendsto (fun i => Q i x y) l (𝓝 (spinCorrelation ν (y - x))))
    (K : Finset Site) (u v : Profile) (B : ℝ)
    (hext : ∀ᶠ i in l, ∃ w : Profile, w.support ⊆ K ∧ dot w v = dot u v ∧
      (∑ x ∈ K, ∑ y ∈ K, w x * w y * Q i x y) ≤ B) :
    2 * dot u v - energy ν v ≤ B := by
  apply h.le_of_local_covariances Q hQ K
  filter_upwards [hext] with i hi
  obtain ⟨w, hw, hd, hv⟩ := hi
  have htrial := h.le_energy w v
  rw [hd] at htrial
  exact ⟨w, hw, sub_le_comm.mp htrial, hv⟩

end HasEnergyBound
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
