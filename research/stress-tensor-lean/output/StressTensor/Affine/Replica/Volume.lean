module

public import StressTensor.Affine.Replica.Cut

/-! For a box of arbitrary size one may pay its volume directly in the
Laplace parameter. This gives the Hilbert–Schmidt estimate before any
choice of the box growth exponent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Signal

theorem volume_exp (ν : CriticalState) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (bad : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        moment ν π b (s^θ/M^3) ≤ K := by
  obtain ⟨c⟩ := control_nonempty ν
  obtain ⟨γ, A, hγ, hA, hscale⟩ := Amplified.exists_grid_cost ν c.pos hd
  obtain ⟨u⟩ := power_nonempty hδ hδ' c.gain hγ
  let I := cost (Fintype.card GridColor.Color) 8 A γ * (2 : ℝ)^(3/2 - 2*γ)
  let J := A * (4 * ((4 : ℝ)^c.ζ)^2 + 16)
  have hε := u.eps_pos
  refine ⟨20*u.ε, 2 * Real.exp (I^2/2 + J), by positivity, by positivity, ?_⟩
  filter_upwards [u.window c.B] with s hw
  obtain ⟨m, n, r, w⟩ := hw
  have hs := zero_lt_one.trans_le w.one
  have h1 := Real.one_le_rpow w.one hε.le
  intro M hm D b κ _ π bad hv hb hπ hbad hgood
  have hfit : Fits π r := fun i j hij => w.diameter _ (hπ i j hij)
  have hsize (k : ℕ) (hk : k ≤ n) := hscale s m w.lower w.upper k (hk.trans w.stop) M hm
  have ht : 0 ≤ s^(20*u.ε)/M^3 := by positivity
  refine (finite_cost c hfit w.radius w.large w.stop w.lower hm hv hd hb
    (Real.rpow_nonneg hs.le (-δ)) hbad hgood hγ hA hsize ht).trans ?_
  have hx := dyadicWidth_pos (m+1) n
  have hc := Power.cost_nonneg hγ (show 0 ≤ M^3 * A by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) zero_le_two
  · rw [← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold early; positivity)
      (le_trans ?_ (w.early_le le_rfl h1 hA)) 2) zero_le_two
    have he (x : ℝ) : early M A γ x = M^3 * early 1 A γ x := by
      unfold early cost
      ring
    rw [he, mul_comm (M^3), mul_assoc, mul_div_cancel₀ _ (by positivity)]
  · refine le_trans ?_ (w.late_le le_rfl h1 hA)
    have he (x η ρ : ℝ) : late M A γ x η ρ = M^3 * late 1 A γ x η ρ := by
      unfold late
      ring
    rw [he, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end StressTensor.Affine.Replica
end
