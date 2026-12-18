module

public import StressTensor.Local.Rotated.Wave
public import StressTensor.Local.RotatedSensor.Report
public import StressTensor.Native.Rational.Limit.Center.Basic

/-! Transfer the common Gaussian reading back to the original Ising
state on both sides. The two lattice centers can move independently,
subject only to the specified reflected limiting positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial
open StressTensor.Affine (strength velocity)
open StressTensor.Affine.Rotated (Labels)
open Schedule (localScore masked pure)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M L : ℕ} {s : ℕ → ℕ} {R : ℕ → ℝ}
    {x x' : ℕ → Site} {y : Point 2} {f : RealTest}

theorem inner_relax (hδ : 0 < δ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L} :=
  fun _ hx => ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega : M ≤ 2*M)) hδ.le) (hf hx).1, (hf hx).2⟩

theorem ordinary_report (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (A : Tensor) (S : Finset (Labels M))
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n:ℝ)/R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : 2*M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop,
      (∫ σ, Embedding.score ν A M (s n) S σ *
        Real.cos ((z (R n)⁻¹:ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f)
          ∂ν.val.toMeasure) =
      ∫ y, localScore s (2*L) ν (width_le hML) A 0 n y *
        (masked s (2*L) ν (ordinary M L S ∘ s) n y *
          Remote.cosine (Remote.sensor ν z f (R n) (x n) (s n) (2*L)) y)
            ∂pure s (2*L) n := by
  have ht := RotatedSensor.enlarge hδ (by omega : L ≤ 2*L) (inner_relax hδ hf)
  have hw : M < 2*L := by omega
  filter_upwards [Remote.sensor_vanishes ν z hR hs hratio hδ hx hw ht,
    Remote.sensor_reads ν z hR hs hratio hδ hx hw ht] with n hv hr
  have he := Remote.cosine_report ν (strength ν (s n)) (velocity A 0) 0
    (Embedding.mask M S (s n)) (box_subset (s n) (width_le hML)) hv
  simp only [hr, Schedule.input_density] at he
  exact he

theorem shared (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : 0 < M) (hML : 2*M < L)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n:ℝ)/R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hx' : Tendsto (fun n => latticePoint (R n)⁻¹ (x' n)) atTop (𝓝 ((householder u).mulVec y)))
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (hf' : tsupport ((mirror u).pull f : Point 2 → ℝ) ⊆ {v |
      δ*((2*M:ℕ):ℝ) < ‖v-(householder u).mulVec y‖ ∧ ‖v-(householder u).mulVec y‖ < δ*L})
    (S : Finset (Labels M)) :
    ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, RotatedCenter.active ν u A M (s n) S σ * Real.cos ((z (R n)⁻¹:ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ * Real.cos ((z (R n)⁻¹:ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n)) ((mirror u).pull f))
          ∂ν.val.toMeasure) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := Local.cosine_limit h hM (by omega : M < L) hR hs hratio hδ hx'
    (inner_relax hδ hf') A S
  obtain ⟨w,hw,hr⟩ := RotatedSensor.matching h hR hs hratio hδ hx hx' hML hf hf'
  obtain ⟨w',hw'⟩ := Remote.tendsto_sensor h hR hs hratio hδ hx
    (by omega : 2*M < 4*L) (RotatedSensor.enlarge hδ (by omega) hf)
  have hd := reading h u A hM hML hs S hw hw' hr
  have ht := hl.sub hd
  rw [sub_zero] at ht
  refine ⟨l,ht.congr' ?_,hl⟩
  filter_upwards [ordinary_report ν z A S hR hs hratio hδ hx' hML hf',
    RotatedSensor.cosine_report ν z u (transform (householder u) A) S
      hR hs hratio hδ hx hML hf] with n ho hn
  rw [ho,sub_sub_cancel]
  exact hn.symm

end StressTensor.Local.Rotated
end
