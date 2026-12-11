module

public import NonGaussianQFT.Cutoff.Fill
public import NonGaussianQFT.Cutoff.Residual
public import NonGaussianQFT.Cutoff.Parameter
public import NonGaussianQFT.Energy.Obstacle

/-! On a low-record chain the cost of correcting a tent on all attached
sites can be made arbitrarily small in its natural energy units. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter

private theorem terminal_cost {χ Y V J B L ρ q : ℝ} {N : ℕ}
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hρ : 0 ≤ ρ)
    (hχ : χ ≤ J * Y * (L^2)^N) (h : L^2 * ρ ≤ q) :
    V * (B * χ * ρ^N) ≤ V * B * J * Y * q^N := by
  calc
    _ ≤ V * (B * (J * Y * (L^2)^N) * ρ^N) := by gcongr
    _ = V * B * J * Y * (L^2 * ρ)^N := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

/-- The same exponent allowance and the same lower cutoff on the number
of layers work for every translated test and each of the three mirrors. -/
theorem HasPrefixTail.exists_correction {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (h : HasPrefixTail ν d α C ρ) (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ' : ρ < 1) {C₀ δ : ℝ} (h₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ (L : ℝ) (N₀ : ℕ), 1 < L ∧ 0 < N₀ ∧
      ∀ t N : ℕ, 0 < t → t < d^16 → N₀ ≤ N →
        (∀ j : ℕ, j ≤ N → boxSusceptibility ν (rad d t N 0) ≤
          C₀ * ((d : ℝ)^24 * L)^j * boxSusceptibility ν (rad d t N j)) →
        CanCorrect ν (rad d t N 0) δ := by
  obtain ⟨q, hq, hq'⟩ := exists_between hρ'
  obtain ⟨K, hK, hf⟩ := h.exists_fill_bound hd hα hC hρ hq hq' h₀
  obtain ⟨B, hB, hc⟩ := h.exists_selected_card_le hd hα hC hρ
  obtain ⟨V, hV, hv⟩ := exists_energy_residual_le ν
  obtain ⟨J, hJ, hj⟩ := exists_record_last_bound ν h₀ d
  obtain ⟨n, L, N₀, hn, hn₀, hL, hL', hLρ, hpow, herr⟩ :=
    exists_error_control (J := V * B * J) hK hρ hq hq' hδ
  refine ⟨L, N₀, hL, hn.trans_le hn₀, ?_⟩
  intro t N ht ht' hN hr i a ha
  let s := rad d t N 0
  let Y := (s : ℝ)^3 / boxSusceptibility ν s
  let v := shift a (tent s)
  let b := layer ν d t N n α a
  let T := α * (n : ℝ)
  let F (A : Finset Site) := energy ν (fill v (b A) T N)
  let R (A : Finset Site) := ((selected ν d t N n α a A N).card : ℝ)
  let u (A : Finset Site) := corrected v (b A) T N A
  have hnN := hn₀.trans hN
  have hY : 0 ≤ Y := div_nonneg (by positivity) (ν.boxSusceptibility_pos s).le
  refine ⟨fun _ => u, ?_, ?_⟩
  · filter_upwards [eventually_subset_box v.support] with r hr'
    intro A
    apply (support_corrected_subset v (b A) T N A).trans
    exact Finset.sdiff_subset_sdiff (fun x hx =>
      Finset.mem_filter.mpr ⟨hr' hx, deep_tent_support ha x hx⟩) (Finset.Subset.refl _)
  · have hterm : V * (B * boxSusceptibility ν s * ρ^N) ≤ V * B * J * Y * q^N :=
      terminal_cost hV.le hJ.le hB.le hY hρ.le (hj t N L ht ht' hL.le hr) hLρ
    filter_upwards [hf t N n ht hn hnN L hL.le hL' hLρ hpow hr i a ha,
      hc t N n ht hnN i a ha] with r hfill hcard
    have hlast : attached r i R ≤ B * boxSusceptibility ν s * ρ^N := by
      simpa only [ite_eq_right (not_lt_of_ge hnN)] using hcard N le_rfl
    calc
      _ ≤ attached r i (fun A => 2 * F A + V * R A) :=
        attached_mono fun A => hv d t N n hd ht hn hnN α hα a A
      _ = 2 * attached r i F + V * attached r i R := by
        rw [attached_add, attached_const_mul, attached_const_mul]
      _ ≤ 2 * (K * Y / n) + V * (B * boxSusceptibility ν s * ρ^N) :=
        add_le_add (mul_le_mul_of_nonneg_left hfill (by norm_num))
          (mul_le_mul_of_nonneg_left hlast hV.le)
      _ ≤ 2 * (K * Y / n) + V * B * J * Y * q^N := add_le_add_right hterm _
      _ = (2 * K / n + V * B * J * q^N) * Y := by ring
      _ ≤ δ * Y := mul_le_mul_of_nonneg_right (herr N hN) hY

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
