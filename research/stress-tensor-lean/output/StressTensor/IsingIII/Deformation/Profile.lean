module

public import StressTensor.IsingIII.Deformation.Envelope
import StressTensor.IsingIII.Deformation.Cone
import StressTensor.IsingIII.Deformation.Integral
import StressTensor.IsingIII.Strain.Integral
import StressTensor.IsingIII.Strain.Window
import StressTensor.Charge.Response
import StressTensor.Measurement.Axis
import Mathlib.Tactic.Linarith

/-! A fixed direction and a fixed window shape give a signed gap
between two magnetic means. The gain is measured in the original
magnetic units and is independent of the center and scale. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion (transport)
open scoped Topology
open Strain (window window_unit window_norm window_direction transport_support)

/-- All translates at distance less than r from p can be used at any
positive separation smaller than r. -/
structure Profile (F : Change) (μ : FieldLaw) (Δ : ℝ) (p : Point 2) where
  f : RealTest
  g : RealTest
  left : Score.Window f
  right : Score.Window g
  left_bound : ∀ z ∈ tsupport ⇑f, ‖z‖ ≤ 1
  right_bound : ∀ z ∈ tsupport ⇑g, ‖z‖ ≤ 1
  r : ℝ
  d : ℝ
  b : ℝ
  small : r ≤ 1 / 2
  radius_pos : 0 < r
  sign : d = 1 ∨ d = -1
  gap_pos : 0 < b
  gap : ∀ q : Point 2, dist q p < r → ∀ (s : ℝ) (hs : 0 < s), s < r →
    ∀ u w : RealTest, F.Pulls (transport q hs f) u → F.Pulls (transport q hs g) w →
      b ≤ s ^ (2 * Δ) * d *
        (mixedMoment μ ![u,w] - mixedMoment μ ![transport q hs f, transport q hs g])

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ δ d c : ℝ} {F : Change} {p e : Point 2}

private theorem profile_of_cone (h : IsMagneticCFTLimit ν z μ R Δ)
    (he : radius e = 1) (hδ : 0 < δ) (hd : d = 1 ∨ d = -1) (hc : 0 < c)
    (hcone : ∀ y u : Point 2, dist y p < δ → dist u e < δ → ∀ s : ℝ, 0 < s → s < δ →
      c ≤ d * (F.ratio Δ (y + s • u) y - 1)) :
    Nonempty (Profile F μ Δ p) := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between (lt_min (half_pos one_pos) hδ)
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr
  have hf := window_unit hρ e
  have hg := window_unit hρ (-e)
  have hf' : Score.Window (window ρ e) := ⟨hf.hasCompactSupport,hf.nonneg,hf.mass⟩
  have hg' : Score.Window (window ρ (-e)) := ⟨hg.hasCompactSupport,hg.nonneg,hg.mass⟩
  have hb : ∀ y ∈ tsupport ⇑(window ρ (-e)), ‖y‖ ≤ 1 :=
    fun _ hy => window_norm hρ hr₁ (by simpa only [radius, Pi.neg_apply, neg_sq] using he) hy
  have hsep := Strain.windows_disjoint hρ hr₁ he
  have hm := Strain.moment_pos h (Charge.compact_pair hf'.compact hg'.compact)
    hf'.nonneg hg'.nonneg hsep (Strain.window_nonzero hρ _) (Strain.window_nonzero hρ _)
  refine ⟨⟨_,_,hf',hg',fun _ hx => window_norm hρ hr₁ he hx,hb,min (δ / 2) (1 / 2),d,_,
    min_le_right _ _,lt_min (half_pos hδ) (half_pos one_pos),hd,mul_pos hc hm,?_⟩⟩
  intro q hq s hs hs' u w hu hw
  have hq' := (lt_min_iff.mp hq).1
  have hsδ := (lt_min_iff.mp hs').1
  have htest := Charge.compact_pair (Score.transport_compact q hs hf'.compact)
    (Score.transport_compact q hs hg'.compact)
  have hpoint (x) (hx : x ∈ tsupport ⇑(transport q hs (window ρ e)))
      (y) (hy : y ∈ tsupport ⇑(transport q hs (window ρ (-e)))) :
      c ≤ d * (F.ratio Δ x y - 1) := by
    have hy' := (dist_triangle y q p).trans_lt
      ((add_lt_add ((transport_near hs hb hy).trans_lt hsδ) hq').trans_eq (add_halves _))
    have hu' := (window_direction hρ (transport_support hs hx) (transport_support hs hy)).trans_lt hr₂
    have hrate := hcone y _ hy' hu' s hs (hsδ.trans (half_lt_self hδ))
    rw [smul_sub, smul_inv_smul₀ hs.ne', smul_inv_smul₀ hs.ne',
      sub_sub_sub_cancel_right, add_sub_cancel] at hrate
    exact hrate
  have hg₀ := mean_gap h htest (hf'.positive q hs).2 (hg'.positive q hs).2
    (Strain.transport_disjoint q hs hsep) hu hw hpoint
  have ht := mul_le_mul_of_nonneg_left hg₀ (Real.rpow_pos_of_pos hs (2 * Δ)).le
  rw [mul_left_comm _ c, Score.pair_transport h, ← mul_assoc] at ht
  exact ht

theorem profile_of_direction (h : IsMagneticCFTLimit ν z μ R Δ) (he : radius e = 1)
    (hne : F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ) ≠ 1) :
    Nonempty (Profile F μ Δ p) := by
  obtain ⟨_,_,_,hδ,hd,hc,hcone⟩ := Change.exists_cone_of_direction he hne
  exact profile_of_cone h he hδ hd hc hcone

theorem profile_of_anisotropic (h : IsMagneticCFTLimit ν z μ R Δ) (han : F.Anisotropic p) :
    Nonempty (Profile F μ Δ p) := by
  obtain ⟨_,_,_,_,he,hδ,hd,hc,hcone⟩ := Change.exists_cone (Measurement.dimension_pos h) han
  exact profile_of_cone h he hδ hd hc hcone

end StressTensor.IsingIII.Deformation
