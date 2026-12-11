module

public import NonGaussianQFT.Annulus.Basic

/-! The length of the initial averaging window is chosen before the
exponent loss in the record bound. The terminal error is then uniformly
small for all sufficiently long chains. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter
open scoped Topology

private theorem exists_loss_factor {ρ q : ℝ} (hq : ρ < q) (n : ℕ) :
    ∃ L : ℝ, 1 < L ∧ L ≤ 2 ∧ L^2 * ρ ≤ q ∧ (L^2)^n ≤ 2 := by
  have h₁ : ContinuousAt (fun t : ℝ => t^2 * ρ) 1 := by fun_prop
  have h₂ : ContinuousAt (fun t : ℝ => (t^2)^n) 1 := by fun_prop
  have h₃ : ∀ᶠ t in 𝓝 (1 : ℝ), t^2 * ρ < q :=
    h₁.eventually (gt_mem_nhds (by simpa using hq))
  have h₄ : ∀ᶠ t in 𝓝 (1 : ℝ), (t^2)^n < 2 :=
    h₂.eventually (gt_mem_nhds (by norm_num))
  have he : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t ∧ t < 2 ∧ t^2 * ρ < q ∧ (t^2)^n < 2 :=
    (show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
      (((show ∀ᶠ t in 𝓝 (1 : ℝ), t < 2 from gt_mem_nhds (by norm_num)).and
        (h₃.and h₄)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨L, hL, ht, hρ, hpow⟩ := he.exists
  exact ⟨L, hL, ht.le, hρ.le, hpow.le⟩

/-- Select a window, then a permissible loss factor, then a length threshold. -/
theorem exists_error_control {K J ρ q δ : ℝ} (hK : 0 < K)
    (hρ : 0 < ρ) (hq : ρ < q) (hq' : q < 1) (hδ : 0 < δ) :
    ∃ (n : ℕ) (L : ℝ) (N₀ : ℕ), 0 < n ∧ n ≤ N₀ ∧ 1 < L ∧ L ≤ 2 ∧
      L^2 * ρ ≤ q ∧ (L^2)^n ≤ 2 ∧
      ∀ N : ℕ, N₀ ≤ N → 2 * K / n + J * q^N ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K / δ)
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  have hn'' : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have hsmall : 2 * K / n < δ / 2 := by
    rw [div_lt_iff₀ hn'']
    linarith only [(div_lt_iff₀ hδ).mp hn]
  obtain ⟨L,hL,hL',hρL,hLn⟩ := exists_loss_factor hq n
  have ht : Tendsto (fun N : ℕ => J * q^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hρ.trans hq).le hq').const_mul J
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_lt_const (half_pos hδ))
  refine ⟨n,L,max R n,hn',le_max_right _ _,hL,hL',hρL,hLn,fun N hN => ?_⟩
  exact (add_le_add hsmall.le (hR N ((le_max_left _ _).trans hN)).le).trans_eq (add_halves _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
