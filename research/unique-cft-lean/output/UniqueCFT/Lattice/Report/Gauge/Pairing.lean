module

public import UniqueCFT.Lattice.Report.Gauge.Cost
public import UniqueCFT.Lattice.Report.Gauge.Fine
import Mathlib.Tactic.Linarith

/-! Projection to one cell and decoupling of one small central probe.
The choice of support radius precedes the block ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Classical Topology

abbrev inner (D : ℕ) (z : Site) (r : ℝ) := translate (D • z) (Annulus.core r (D:ℝ)⁻¹)

def Forecast (ν : CriticalState) (D : ℕ) (r C : ℝ) : Prop :=
  ∀ (z : Site) (F : Reading), SpinLocal (inner D z r) F →
    ∃ Q : Reading, SpinLocal (Seam.cell D z) Q ∧
      (∀ σ, |Q σ| ≤ C * (∫ τ, |F τ| ∂ν.val.toMeasure)) ∧
      ∀ (T : Finset Site) (G : Reading), SpinLocal T G → Disjoint T (Seam.cell D z) →
        (∫ σ, F σ * G σ ∂ν.val.toMeasure) = (∫ σ, Q σ * G σ ∂ν.val.toMeasure)

def Small (ν : CriticalState) (D : ℕ) (ρ ε : ℝ) : Prop :=
  ∀ {T : Finset Site} {F X : Reading}, SpinLocal (inner D 0 ρ) F → Positive T X →
    Disjoint T (Seam.cell D 0) →
      |weightedMean ν X F - ∫ σ, F σ ∂ν.val.toMeasure| ≤ ε * (∫ σ, |F σ| ∂ν.val.toMeasure)

variable {ν : CriticalState} {D : ℕ} {z : Site} {T S U : Finset Site}
    {F G X A B : Reading} {r C ρ ε δ m : ℝ}

theorem late_forecast (ν : CriticalState) (hr : 0 < r) (hu : r < 1/2) :
    ∃ C > (0:ℝ), ∀ᶠ D : ℕ in atTop, Forecast ν D r C :=
  exists_forecast ν hr hu

theorem late_small (ν : CriticalState) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ ∀ᶠ D : ℕ in atTop, Small ν D ρ ε := by
  obtain ⟨r,hr,hu,h⟩ := exists_fine ν he
  refine ⟨r,hr,hu,?_⟩
  filter_upwards [h] with D hh T F X hf hx hd
  have hp := hx.mass_pos ν
  rw [weightedMean, div_sub' hp.ne', abs_div, abs_of_pos hp,div_le_iff₀ hp]
  simp_rw [mul_comm (X _) (F _)]
  rw [mul_comm (∫ σ, X σ ∂ν.val.toMeasure) (∫ σ, F σ ∂ν.val.toMeasure)]
  exact hh 0 T F X hf hx.support hd fun σ => (hx.pos σ).le

theorem Small.bound (h : Small ν D ρ ε) (he : 0 ≤ ε) (hf : SpinLocal (inner D 0 ρ) F)
    (hx : Positive T X) (hd : Disjoint T (Seam.cell D 0)) (hb : ∀ σ, |F σ| ≤ 1) :
    |weightedMean ν X F - ∫ σ, F σ ∂ν.val.toMeasure| ≤ ε := by
  have hu := integral_mono (hf.integrable ν.val).abs (integrable_const (1:ℝ)) hb
  exact (h hf hx hd).trans (mul_le_of_le_one_right he (by simpa using hu))

theorem Small.contrast (h : Small ν D ρ ε) (he : 0 ≤ ε) (hf : SpinLocal (inner D 0 ρ) F)
    (hx : Positive T X) (hd : Disjoint T (Seam.cell D 0))
    (hu : Disjoint U (Seam.cell D 0)) (hb : ∀ σ, |F σ| ≤ 1) :
    Contrast ν X F U (3*(ε+ε)) := by
  apply contrast_of_weights hx hf
  intro L hL
  refine (abs_sub_le _ (∫ σ, F σ ∂ν.val.toMeasure) _).trans (add_le_add
    (h.bound he hf (hx.product hL) (Finset.disjoint_union_left.mpr ⟨hd,hu⟩) hb) ?_)
  rw [abs_sub_comm]
  exact h.bound he hf hx hd hb

theorem Forecast.exchange (h : Forecast ν D r C) (hc : 0 ≤ C) (hm : 0 < m)
    (hx : Positive T X) (hf : SpinLocal U F)
    (hxt : Disjoint T (Seam.cell D z)) (hft : Disjoint U (Seam.cell D z))
    (ha : Positive (Seam.cell D z) A) (hb : Positive (Seam.cell D z) B)
    (hla : ∀ σ, m ≤ A σ) (hlb : ∀ σ, m ≤ B σ) (hub : ∀ σ, B σ ≤ 1)
    (hab : SpinLocal (inner D z r) (fun σ => A σ - B σ))
    (hδ : Contrast ν X F (Seam.cell D z) δ) :
    |weightedMean ν (fun σ => X σ * A σ) F - weightedMean ν (fun σ => X σ * B σ) F| ≤
      2 * (C * (∫ σ, |A σ - B σ| ∂ν.val.toMeasure) * δ) / m^2 := by
  obtain ⟨Q,hq,hQ,hpair⟩ := h z _ hab
  refine hδ.change hx ha hb hm hla hlb hub hq
    (mul_nonneg hc (integral_nonneg (fun _ => abs_nonneg _))) hQ ?_ ?_
  · have hh := pairing_mean ν hx.support ha.support hb.support
      (U := T) (F := fun _ => 1) (fun _ _ _ => rfl)
      (hpair (T ∪ T) (fun σ => X σ * 1) (hx.support.product (fun _ _ _ => rfl))
        (Finset.disjoint_union_left.mpr ⟨hxt,hxt⟩))
    simpa only [one_mul] using hh
  · exact pairing_mean ν hx.support ha.support hb.support hf
      (hpair _ _ (hx.support.product hf) (Finset.disjoint_union_left.mpr ⟨hxt,hft⟩))

end UniqueCFT.Report.Gauge
end
