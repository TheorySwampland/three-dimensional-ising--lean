module

public import StressTensor.Local.Embedding.Window
public import StressTensor.Local.Embedding.Center
public import StressTensor.Affine.Comparison
import Mathlib.Tactic.FieldSimp

/-! Riemann transfer for a centered affine cell against a general
exterior cylinder. The continuum value is common to all sequences of
positive limiting detector width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open StressTensor.Affine.Rotated (Labels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

variable {ν : CriticalState} {ρ : RealTest} {δ : ℝ} {M : ℕ}
    {A : Tensor} {F : ℝ → ℕ → Site → ℝ} {G : ℝ → SpinConfiguration → ℝ}

theorem cut_riemann (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hδ : 0 < δ) (h : ∀ y ∈ tsupport ⇑ρ, AtPoint F δ y) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => (s n:ℝ)^(-3:ℝ) *
        ∑ x ∈ Affine.innerBox (R n), ρ (latticePoint (R n)⁻¹ x) * F (R n) (s n) x)
        atTop (𝓝 l) := by
  have hb : tsupport ⇑ρ ⊆ {x | ‖x‖ < 1} :=
    fun x hx => (hi x hx).trans (by norm_num)
  have hc : HasCompactSupport ⇑ρ :=
    (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset (isClosed_tsupport _)
      (fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hb hx).le))
  obtain ⟨l,hl⟩ := riemann hc hb hδ h
  refine ⟨(δ⁻¹)^3*l,fun R s hR hs hr =>
    (((hr.inv₀ hδ.ne').pow 3).mul (hl R s hR hs hr)).congr' ?_⟩
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop 0)] with n hn hp
  have he : Affine.innerBox (R n) ⊆ box ⌊R n⌋₊ :=
    fun _ hx => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hx).trans (Nat.floor_mono (by linarith)))
  rw [← Finset.sum_subset he (fun i _ ho => by
    rw [not_ne_iff.mp (mt (Affine.support_inner hn hi) ho), zero_mul]),
    ← mul_assoc, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
  congr 1
  have hp' : (0:ℝ) < s n := Nat.cast_pos.mpr hp
  field_simp

def single (ν : CriticalState) (M : ℕ) (A : Tensor) (G : ℝ → SpinConfiguration → ℝ)
    (R : ℝ) (s : ℕ) (x : Site) : ℝ :=
  ∫ σ, shiftReading x (Affine.affineIncrement ν s M A) σ * G R σ ∂ν.val.toMeasure

theorem single_limit {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site}
    (hs : Tendsto s atTop atTop)
    (hg : ∀ᶠ n in atTop, ∃ S : Finset Site, SpinLocal S
      (fun σ : SpinConfiguration => G (R n) (fun i => σ (i - x n))))
    (hp : ∀ S : Finset (Labels M), ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, score ν A M (s n) S σ * G (R n) (fun i => σ (i-x n)) ∂ν.val.toMeasure) atTop (𝓝 l))
    (hm : ∃ l : ℝ, Tendsto (fun n => ∫ σ, uncentered ν A M (s n) σ ∂ν.val.toMeasure)
      atTop (𝓝 l))
    (hb : ∃ l : ℝ, Tendsto (fun n => ∫ σ, G (R n) (fun i => σ (i-x n)) ∂ν.val.toMeasure)
      atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n => single ν M A G (R n) (s n) (x n)) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := increment_limit hs hg hp hm hb
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [hg] with n hn
  obtain ⟨_,ht⟩ := hn
  exact translate_pair (H := G (R n)) ν (x n) (Affine.increment_local _ _ _ _) ht

theorem cut_limit (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hδ : 0 < δ) (h : ∀ y ∈ tsupport ⇑ρ, AtPoint (single ν M A G) δ y) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => Affine.cut ν ρ A (G (R n)) (R n) (s n) M) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := cut_riemann hi hδ h
  refine ⟨l,fun R s hR hs ht => (hl R s hR hs ht).congr fun n => ?_⟩
  simp only [single, Affine.cut, Affine.probe, Affine.cropped, Affine.increment_shift]

end StressTensor.Local.Embedding
end
