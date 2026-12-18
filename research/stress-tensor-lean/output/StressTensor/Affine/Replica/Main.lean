module

public import StressTensor.Affine.Replica.Cut

/-! An absolute exponential bound for the overlap of two discarded
signals drawn from the critical marginal. The proof uses the original
spin measure at every scale. No separate relative-variance subgaussian
estimate for signed magnetization is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Signal

/-- Formula (3) for a site-weighted signal and an arbitrary partition.
The block labels need not form a full grid. A site may be marked bad
whenever its block meets a jump of the mask. -/
theorem high_exp (ν : CriticalState) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ ε θ K : ℝ, 0 < ε ∧ 0 < θ ∧ 0 < K ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ s^ε →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (bad : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        moment ν π b (s^(20*θ)) ≤ K := by
  obtain ⟨c⟩ := control_nonempty ν
  obtain ⟨γ, A, hγ, hA, hscale⟩ := Amplified.exists_grid_cost ν c.pos hd
  obtain ⟨u⟩ := power_nonempty hδ hδ' c.gain hγ
  let I := cost (Fintype.card GridColor.Color) 8 A γ * (2 : ℝ)^(3/2 - 2*γ)
  let J := A * (4 * ((4 : ℝ)^c.ζ)^2 + 16)
  refine ⟨u.ε, u.ε, 2 * Real.exp (I^2/2 + J), u.eps_pos, u.eps_pos, by positivity, ?_⟩
  filter_upwards [u.window c.B] with s hw
  obtain ⟨m, n, r, w⟩ := hw
  have hs := zero_lt_one.trans_le w.one
  intro M hm hM D b κ _ π bad hv hb hπ hbad hgood
  have hfit : Fits π r := fun i j hij => w.diameter _ (hπ i j hij)
  have hsize (k : ℕ) (hk : k ≤ n) := hscale s m w.lower w.upper k (hk.trans w.stop) M hm
  have ht := Real.rpow_pos_of_pos hs (20*u.ε)
  refine (finite_cost c hfit w.radius w.large w.stop w.lower hm hv hd hb
    (Real.rpow_nonneg hs.le (-δ)) hbad hgood hγ hA hsize ht.le).trans ?_
  have hx := dyadicWidth_pos (m+1) n
  have hc := Power.cost_nonneg hγ (show 0 ≤ M^3 * A by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ (w.late_le hm hM hA)))
    zero_le_two
  rw [← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by unfold early; positivity) (w.early_le hm hM hA) 2) zero_le_two

end StressTensor.Affine.Replica
end
