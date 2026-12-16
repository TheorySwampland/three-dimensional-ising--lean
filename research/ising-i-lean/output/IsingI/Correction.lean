module

public import IsingI.Correction.Cover
public import NonGaussianQFT.Energy.Obstacle
import IsingI.Gradient
import IsingI.Mask
import NonGaussianQFT.Cutoff.Parameter

/-! Energy estimate for a terminal box correction. The coefficient in the
record bound may be chosen after the allowed geometric loss is fixed. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
open IsingI.BoxHit IsingI.Correction Filter
open scoped Topology

/-- Apply the energy upper bound at the radius of the bad boxes, retaining
the gradient contribution from the fill as a separate term. -/
private theorem exists_residual_price (ν : CriticalState) :
    ∃ V : ℝ, 0 < V ∧ ∀ r s : ℕ, 0 < r → r ≤ s →
      ∀ (a : Site) (F : Profile) (B A : Finset Site),
        let v := shift a (tent s)
        (∀ x, 0 ≤ F x ∧ F x ≤ v x) →
        (∀ x ∈ A, x ∈ v.support → F x ≠ v x → ∃ o ∈ B, x - o ∈ box r) →
        ∃ u : Profile, u.support ⊆ v.support \ A ∧
          energy ν (v - u) ≤ 2 * energy ν F + V *
            ((r : ℝ)^3 / boxSusceptibility ν r * B.card +
              (r : ℝ)^2 / boxSusceptibility ν r * gradientSq F) := by
  obtain ⟨C, hC, hc⟩ := ν.hasEnergyBound.upper
  obtain ⟨K, hK, hk⟩ := exists_mask
  refine ⟨2 * C * K, by positivity, ?_⟩
  intro r s hr hrs a F B A v hF hcover
  obtain ⟨g, hg, hcost⟩ := hk r s hr hrs a F B A hF hcover
  refine ⟨v - F - g, hg, ?_⟩
  rw [show v - (v - F - g) = F + g by abel]
  have hE := (hc r hr g).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost hC.le) (ν.boxSusceptibility_pos r).le)
  calc
    _ ≤ 2 * (energy ν F + energy ν g) := by
      rw [← ν.hasEnergyBound.parallelogram]
      exact le_add_of_nonneg_right (energy_nonneg _ _)
    _ ≤ 2 * (energy ν F + C * (K * ((r : ℝ)^3 * B.card +
        (r : ℝ)^2 * gradientSq F)) / boxSusceptibility ν r) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (by norm_num)
    _ = _ := by ring

/-- Choose the window and the loss before the coefficient of the last
geometric term. Only the length threshold depends on that coefficient. -/
private theorem correction_budget {K ρ q δ : ℝ} (hK : 0 < K)
    (hρ : 0 < ρ) (hq : ρ < q) (hq' : q < 1) (hδ : 0 < δ) :
    ∃ (n : ℕ) (L : ℝ), 0 < n ∧ 1 < L ∧ L ≤ 2 ∧ L^2 * ρ ≤ q ∧ (L^2)^n ≤ 2 ∧
      ∀ T : ℝ, ∃ N₀ : ℕ, n ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → 2 * K / n + T * q^N ≤ δ := by
  obtain ⟨n, L, N₁, hn, _, hL, hL', hLρ, hpow, herr⟩ :=
    exists_error_control (J := 0) hK hρ hq hq' (half_pos hδ)
  have hsmall : 2 * K / n ≤ δ / 2 := by simpa using herr N₁ le_rfl
  refine ⟨n, L, hn, hL, hL', hLρ, hpow, fun T => ?_⟩
  have hlim : Tendsto (fun N : ℕ => T * q^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hρ.trans hq).le hq').const_mul T
  obtain ⟨N₂, ht⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hδ))
  refine ⟨max n N₂, le_max_left _ _, fun N hN => ?_⟩
  exact (add_le_add hsmall (ht N ((le_max_right _ _).trans hN)).le).trans_eq (add_halves δ)

/-- At every sufficiently long record interval the translated tent admits
a cheap correction, uniformly in the absolute sizes of `r` and `t`. The
constant `B` of the box tail and the comparison constant `J` may depend
on the chosen loss `L`. -/
theorem exists_box_correction {ν : CriticalState} {d : ℕ} {α C ρ C₀ δ : ℝ}
    (h : HasPrefixTail ν d α C ρ) (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (h₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ L : ℝ, 1 < L ∧ ∀ B J : ℝ, 0 < B → 0 < J →
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ r M t N : ℕ, 0 < r → 1 ≤ M → M*r ≤ t → N₀ ≤ N →
        HasBoxPrefixTail ν d r M α B ρ →
        let s := rad d t N 0
        (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤
          C₀ * ((d:ℝ)^24 * L)^j * boxSusceptibility ν (rad d t N j)) →
        boxSusceptibility ν s ^ 2 / (s:ℝ)^3 ≤
          J * (boxSusceptibility ν r ^ 2 / (r:ℝ)^3) * (L^2)^N →
        CanCorrect ν s δ := by
  obtain ⟨q, hq, hq'⟩ := exists_between hρ'
  obtain ⟨H, hH, hfill⟩ := h.exists_fill_bound hd hα hC hρ hq hq' h₀
  obtain ⟨G, hG, hgrad⟩ := h.exists_gradient_bound hd hα hC hρ hq hq' h₀
  obtain ⟨V, hV, hv⟩ := exists_residual_price ν
  obtain ⟨n, L, hn, hL, hL', hLρ, hpow, hbudget⟩ :=
    correction_budget (K := H + V * G / 2) (by positivity) hρ hq hq' hδ
  refine ⟨L, hL, fun B J hB hJ => ?_⟩
  obtain ⟨N₀, hn₀, herr⟩ := hbudget (V * (125 * B * J))
  refine ⟨N₀, hn.trans_le hn₀, ?_⟩
  intro r M t N hr hM hMt hN hbox s hrec hχ i a ha
  have hrt : r ≤ t := (Nat.le_mul_of_pos_left r hM).trans hMt
  have ht := hr.trans_le hrt
  have hnN := hn₀.trans hN
  have hrs : r ≤ s := hrt.trans (by
    simpa only [rad_last] using rad_antitone (d := d) (by omega) t N (Nat.zero_le N))
  obtain ⟨O, hO⟩ := exists_cover a hr hrs
  let v := shift a (tent s)
  let F (A : Finset Site) := fill v (layer ν d t N n α a A) (α * (n : ℝ)) N
  let U (A : Finset Site) := bad ν d t N r α O A
  let P (A : Finset Site) := (r : ℝ)^3 / boxSusceptibility ν r * (U A).card
  let Q (A : Finset Site) := (r : ℝ)^2 / boxSusceptibility ν r * gradientSq (F A)
  let Y := (s : ℝ)^3 / boxSusceptibility ν s
  have hY : 0 ≤ Y := div_nonneg (by positivity) (ν.boxSusceptibility_pos _).le
  have hF (A : Finset Site) (x : Site) : 0 ≤ F A x ∧ F A x ≤ v x := by
    apply fill_bounds (by positivity) _ (fun _ _ => layer_nonneg _ _ _ _ _ _ _ _ _ _)
    rw [show v x = _ from shift_apply _ _ _]
    exact tent_nonneg _ _
  have hu (A : Finset Site) : ∃ u : Profile, u.support ⊆ v.support \ A ∧
      energy ν (v - u) ≤ 2 * energy ν (F A) + V * (P A + Q A) :=
    hv r s hr hrs a (F A) (U A) A (hF A) (hO.unsaturated hd ht hn hnN hrt hα A)
  choose u hus hue using hu
  refine ⟨fun _ => u, ?_, ?_⟩
  · filter_upwards [eventually_subset_box v.support] with R hR
    intro A
    exact (hus A).trans (Finset.sdiff_subset_sdiff (fun x hx =>
      Finset.mem_filter.mpr ⟨hR hx, deep_tent_support ha x hx⟩) (Finset.Subset.refl _))
  · filter_upwards [hfill t N n ht hn hnN L hL.le hL' hLρ hpow hrec i a ha,
      hgrad t N n ht hn hnN r hr hrt L hL.le hL' hLρ hpow hrec i a ha,
      hO.terminal hd hr ht hMt ha hbox hB hρ hJ hLρ hχ] with R h₁ h₂ h₃
    calc
      _ ≤ attached R i (fun A => 2 * energy ν (F A) + V * (P A + Q A)) := attached_mono hue
      _ = 2 * attached R i (fun A => energy ν (F A)) +
          V * (attached R i P + attached R i Q) := by
        rw [attached_add, attached_const_mul, attached_const_mul, attached_add]
      _ ≤ 2 * (H * Y / n) + V * (125 * B * J * q^N * Y + G * Y / n) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) hV.le)
      _ = (2 * (H + V * G / 2) / n + V * (125 * B * J) * q^N) * Y := by ring
      _ ≤ δ * Y := mul_le_mul_of_nonneg_right (herr N hN) hY

end IsingI
end
