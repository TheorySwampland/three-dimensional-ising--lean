module

public import UniqueCFT.Lattice.Report.Response.Orbit.Record
public import UniqueCFT.Lattice.Report.Response.Orbit.Cosine
import Mathlib.Tactic.Linarith

/-! A fixed number of future steps can be approximated by one finite
window of the present letter table. Letting this number grow removes
the approximation cost on tests inside the unit cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block (U)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r R ε : ℝ} {f : RealTest} {μ η : FieldLaw} {i j : ℕ → ℕ}

theorem scale_add (s n k l : ℕ) : scale s n (k+l) = scale s n k * n^l := by
  rw [scale_eq,scale_eq,pow_add,Nat.mul_assoc]

def mesh (s n k : ℕ) : ℝ := (scale s n k : ℝ)⁻¹

namespace Orbit

variable {O : Orbit P s n}

theorem Converges.local_approximation (h : O.Converges) (hn : 1 < n)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) (he : 0 < ε) :
    ∃ a : ℝ, ∀ᶠ k in atTop,
      |fieldCosine (normalizedFieldLaw ν p (mesh s n k)) f - a| ≤ ε := by
  have ht : Tendsto (fun l : ℕ => n^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hn
  obtain ⟨l,hl,hu⟩ := (ht.eventually ((h.prediction hR hp).and
    (P.cosine_uniform hR hp hr hf (half_pos he)))).exists
  obtain ⟨a,ha⟩ := hl f
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha _ (half_pos he))
  refine ⟨a,?_⟩
  filter_upwards [eventually_ge_atTop (N+l)] with j hj
  obtain ⟨k,hk,rfl⟩ : ∃ k, N ≤ k ∧ j = k+l := ⟨j-l,by omega,by omega⟩
  have hb := hN k hk
  rw [Real.dist_eq] at hb
  have hc := hu _ (O.state k)
  rw [mesh,scale_add]
  apply abs_le.mpr
  change |(O.law (n^l) k).mean (fun x =>
    Real.cos ((Real.sqrt ((O.state k).second (n^l)))⁻¹ * U (n^l) f P.menu.mark x)) -
    fieldCosine (normalizedFieldLaw ν p ((scale s n k * n^l : ℕ):ℝ)⁻¹) f| ≤ _ at hc
  exact ⟨by linarith only [(abs_le.mp hc).2,(abs_lt.mp hb).1],
    by linarith only [(abs_le.mp hc).1,(abs_lt.mp hb).2]⟩

theorem Converges.local_cosine (h : O.Converges) (hn : 1 < n)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop)
    (hμ : IsSubsequentialScalingLimit ν p (mesh s n ∘ i) μ)
    (hη : IsSubsequentialScalingLimit ν p (mesh s n ∘ j) η)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    fieldCosine μ f = fieldCosine η f := by
  apply eq_of_dist_eq_zero
  by_contra hv
  let ε := dist (fieldCosine μ f) (fieldCosine η f)
  have he : 0 < ε := lt_of_le_of_ne dist_nonneg (Ne.symm hv)
  obtain ⟨a,ha⟩ := h.local_approximation hn hR hp hr hf (by positivity : 0 < ε/3)
  have hm : dist (fieldCosine μ f) a ≤ ε/3 := by
    rw [Real.dist_eq]
    exact le_of_tendsto ((((continuous_fieldCosine f).tendsto μ).comp hμ.2).sub_const a).abs
      (hi.eventually ha)
  have hh : dist (fieldCosine η f) a ≤ ε/3 := by
    rw [Real.dist_eq]
    exact le_of_tendsto ((((continuous_fieldCosine f).tendsto η).comp hη.2).sub_const a).abs
      (hj.eventually ha)
  have hd : ε ≤ ε/3 + ε/3 :=
    (dist_triangle_right _ _ a).trans (add_le_add hm hh)
  linarith only [hd,he]

theorem Converges.local_marginal (h : O.Converges) (hn : 1 < n)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop)
    (hμ : IsSubsequentialScalingLimit ν p (mesh s n ∘ i) μ)
    (hη : IsSubsequentialScalingLimit ν p (mesh s n ∘ j) η)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    μ.toMeasure.map (fun ω => ω f) = η.toMeasure.map (fun ω => ω f) := by
  apply marginal_eq_of_nonneg_cosine hμ hη f
  intro t _
  exact h.local_cosine hn hR hp hi hj hμ hη hr
    ((tsupport_smul_subset_right (fun _ => t) ⇑f).trans hf)

end Orbit
end UniqueCFT.Report
end
