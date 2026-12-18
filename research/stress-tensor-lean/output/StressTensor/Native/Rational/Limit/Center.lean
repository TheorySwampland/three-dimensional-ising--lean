module

public import StressTensor.Native.Rational.Limit.Center.Basic

/-! Common finite-mask limits are preserved by the priority average
and centering in the critical-state law. The two exterior tests may
live at distinct lattice centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedCenter

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine.Rotated (Frame Labels origin domain)
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (averageIncrement cellIncrement)
open scoped Topology

variable {ν : CriticalState} {M : ℕ}
    {G G' : ℕ → SpinConfiguration → ℝ} {s : ℕ → ℕ}

private theorem average_limit {D : ℕ → Finset Site}
    {P : ℕ → Finset (Labels M) → SpinConfiguration → ℝ}
    {L : Finset (Labels M) → ℝ}
    (hp : ∀ n S, SpinLocal (D n) (P n S))
    (hg : ∀ᶠ n in atTop, ∃ T, SpinLocal T (G n))
    (ht : ∀ S, Tendsto (fun n => ∫ σ, P n S σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 (L S))) :
    Tendsto (fun n => ∫ σ, averageIncrement (P n) (origin M) σ * G n σ ∂ν.val.toMeasure)
      atTop (𝓝 (averageIncrement L (origin M))) := by
  let W (n : ℕ) (S : Finset (Labels M)) :=
    ∫ σ, P n S σ * G n σ ∂ν.val.toMeasure
  have hh : Tendsto (fun n => averageIncrement (W n) (origin M))
      atTop (𝓝 (averageIncrement L (origin M))) := by
    simp only [averageIncrement, Fintype.expect_eq_sum_div_card, cellIncrement]
    exact (tendsto_finsetSum _ fun _ _ => (ht _).sub (ht _)).div_const _
  refine hh.congr' ?_
  filter_upwards [hg] with n hn
  obtain ⟨T, hT⟩ := hn
  exact (Embedding.integral_average (ν := ν) (P n) (origin M) (G n)
    fun S => ((hp n S).product hT).integrable ν.val).symm

private theorem centered_limit {D : ℕ → Finset Site}
    {P : ℕ → Finset (Labels M) → SpinConfiguration → ℝ}
    {C : ℕ → SpinConfiguration → ℝ} {L B : Finset (Labels M) → ℝ} {r : ℝ}
    (hp : ∀ n S, SpinLocal (D n) (P n S))
    (ha : ∀ᶠ n in atTop, SpinLocal (D n) (averageIncrement (P n) (origin M)))
    (hc : ∀ᶠ n in atTop, C n = centered ν (averageIncrement (P n) (origin M)))
    (hg : ∀ᶠ n in atTop, ∃ T, SpinLocal T (G n))
    (ht : ∀ S, Tendsto (fun n => ∫ σ, P n S σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 (L S)))
    (hm : ∀ S, Tendsto (fun n => ∫ σ, P n S σ ∂ν.val.toMeasure) atTop (𝓝 (B S)))
    (hb : Tendsto (fun n => ∫ σ, G n σ ∂ν.val.toMeasure) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ σ, C n σ * G n σ ∂ν.val.toMeasure)
      atTop (𝓝 (averageIncrement L (origin M) - averageIncrement B (origin M) * r)) := by
  have h₁ := average_limit hp hg ht
  have h₂ := average_limit (ν := ν) (G := fun _ _ => 1) (L := B) hp
    (.of_forall fun _ => ⟨∅, fun _ _ _ => rfl⟩) (by simpa only [mul_one] using hm)
  simp only [mul_one] at h₂
  refine (h₁.sub (h₂.mul hb)).congr' ?_
  filter_upwards [ha, hc, hg] with n hA hC hG
  obtain ⟨T, hT⟩ := hG
  simp only [hC, centered, sub_mul]
  rw [integral_sub ((hA.product hT).integrable ν.val) ((hT.integrable ν.val).const_mul _),
    integral_const_mul]

theorem pair (u : Point 2) (A : Tensor) (F : ∀ n, Frame (s n))
    (hF : ∀ n, (F n).U = householder u) (hs : Tendsto s atTop atTop)
    (hg : ∀ᶠ n in atTop, ∃ T, SpinLocal T (G n))
    (hg' : ∀ᶠ n in atTop, ∃ T, SpinLocal T (G' n))
    (hp : ∀ S : Finset (Labels M), ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, active ν u A M (s n) S σ * G n σ ∂ν.val.toMeasure)
        atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ * G' n σ ∂ν.val.toMeasure)
        atTop (𝓝 l))
    (hm : ∀ S : Finset (Labels M), ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, active ν u A M (s n) S σ ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ ∂ν.val.toMeasure)
        atTop (𝓝 l))
    (hb : ∃ l : ℝ, Tendsto (fun n => ∫ σ, G n σ ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, G' n σ ∂ν.val.toMeasure) atTop (𝓝 l)) :
    ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, (F n).anchored ν (domain (householder u) 0 (s n) (2*M) M) 0
        (transform (householder u) A) σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Affine.affineIncrement ν (s n) (M:ℝ) A σ * G' n σ
        ∂ν.val.toMeasure) atTop (𝓝 l) := by
  choose L hL hL' using hp
  choose B hB hB' using hm
  obtain ⟨r, hr, hr'⟩ := hb
  have hs' := hs.eventually (eventually_gt_atTop 0)
  refine ⟨_, centered_limit (P := fun n => active ν u A M (s n))
    (fun n => active_local ν u A M (s n))
    (.of_forall fun n => active_average_local ν u A M (s n))
    (hs'.mono fun n hn => oriented ν u A M _ (F n) (hF n) hn) hg hL hB hr, ?_⟩
  refine centered_limit (P := fun n => Embedding.score ν A M (s n))
    (D := fun n => Grid.Box (s n) M) (fun n S => Affine.meanScore_local _ _ _ _ _ _) ?_
    (hs'.mono fun n hn => standard ν A M _ hn) hg' hL' hB' hr'
  filter_upwards [hs'] with n hn
  rw [← Embedding.uncentered_eq ν A hn]
  exact Affine.uncentered_local _ _ _ _ _ _ _

end StressTensor.Local.RotatedCenter
end
