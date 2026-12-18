module

public import StressTensor.Local.Embedding.Main
public import StressTensor.Local.Sine
public import StressTensor.Native.Cut.Stage
public import StressTensor.Bump.Main
import StressTensor.Shear.Cube
import Mathlib.Tactic.Linarith

/-! Exterior data of the unit window. At fixed physical scale and
integer truncation, a single set of Fourier values serves every
admissible sequence of lattice widths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Native.Cut (Stage)
open StressTensor.Native.Fourier (Values UnitTest)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M : ℕ} {ρ : RealTest}

theorem exterior_annulus (hδ : 0 < δ) (hc : δ*M < 1/16)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (f : UnitTest) :
    ∃ L : ℕ, M < L ∧ ∀ y ∈ tsupport ⇑ρ, tsupport ⇑f.val ⊆
      {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L} := by
  obtain ⟨B,hB⟩ := f.property.1.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := exists_nat_gt (max (M:ℝ) ((B+1)/δ))
  refine ⟨L,by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hL),?_⟩
  have he := (div_lt_iff₀' hδ).mp ((le_max_right ..).trans_lt hL)
  intro y hy v hv
  have ho : 1 < radius v := f.property.2 hv
  exact ⟨by linarith only [ho,Shear.radius_bound v,norm_le_norm_sub_add v y,hi y hy,hc],
    by linarith only [he,hB v hv,norm_sub_le v y,hi y hy]⟩

theorem common_moments (h : IsMagneticCFTLimit ν z μ W Δ)
    (hM : 0 < M) (hδ : 0 < δ) (hc : δ*M < 1/16)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) :
    ∃ l : Values, ∀ d : Stage, d.δ = δ → d.M = (M:ℝ) → d.Moments ν z ρ l := by
  have ht (A : Tensor) (f : UnitTest) :
      ∃ r : ℝ, ∀ d : Stage, d.δ = δ → d.M = (M:ℝ) →
        Tendsto (fun n => Affine.cut ν ρ A (d.sensor z false f.val n)
          (d.R n) (d.s n) d.M) atTop (𝓝 r) := by
    obtain ⟨L,hML,ho⟩ := exterior_annulus hδ hc hi f
    obtain ⟨r,hr⟩ := Embedding.cosine_common h hM hML hδ hi f.property.1 ho A
    refine ⟨r,fun d h₁ h₂ => ?_⟩
    rw [h₂]
    exact hr d.R d.s d.grow d.wide (h₁ ▸ d.ratio)
  choose l hl using ht
  refine ⟨fun A b f => if b then 0 else l A f,fun d h₁ h₂ A b f => ?_⟩
  cases b
  · exact hl A f d h₁ h₂
  exact tendsto_const_nhds.congr fun n =>
    (sine_cut ν z ρ A (d.pos n) (d.s n) d.M f.property.1).symm

theorem stage_common (h : IsMagneticCFTLimit ν z μ W Δ) (d : Stage)
    (hd : ∃ L : ℕ, d.M = (L:ℝ)) :
    ∃ l : Values, ∀ e : Stage, e.δ = d.δ → e.M = d.M → e.Moments ν z (Bump.φ 1) l := by
  obtain ⟨L,hL⟩ := hd
  have hc : d.δ * L < 1/16 := by rw [← hL]; exact d.margin
  have hpos : 0 < L := by
    have hh : 0 < (L:ℝ) := by rw [← hL]; linarith only [d.cutoff]
    exact_mod_cast hh
  obtain ⟨l,hl⟩ := common_moments h hpos d.positive hc Bump.phi_inner
  exact ⟨l,fun e h₁ h₂ => hl e h₁ (h₂.trans hL)⟩

theorem stage_moments (h : IsMagneticCFTLimit ν z μ W Δ) (d : Stage)
    (hd : ∃ L : ℕ, d.M = (L:ℝ)) :
    ∃ l : Values, d.Moments ν z (Bump.φ 1) l := by
  obtain ⟨l,hl⟩ := stage_common h d hd
  exact ⟨l,hl d rfl rfl⟩

theorem transfer_moments (h : IsMagneticCFTLimit ν z μ W Δ) {d e : Stage}
    (hd : ∃ L : ℕ, d.M = (L:ℝ)) (hδ : e.δ = d.δ) (hM : e.M = d.M)
    {l : Values} (hl : d.Moments ν z (Bump.φ 1) l) :
    e.Moments ν z (Bump.φ 1) l := by
  obtain ⟨k,hk⟩ := stage_common h d hd
  have he : l = k := funext fun A => funext fun b => funext fun f =>
    tendsto_nhds_unique (hl A b f) (hk d rfl rfl A b f)
  rw [he]
  exact hk e hδ hM

end StressTensor.Local
end
