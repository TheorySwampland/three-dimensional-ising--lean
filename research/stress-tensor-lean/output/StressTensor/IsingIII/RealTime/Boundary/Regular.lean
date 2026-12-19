module

public import StressTensor.IsingIII.RealTime.Boundary.Side
public import StressTensor.IsingIII.RealTime.Glue.Limit
import Mathlib.Tactic.Linarith

/-! Fixing a smaller damping time gives holomorphy in each open half
of the disk. The transverse identity at real exterior times then
determines a common continuous extension for complex exterior times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open Transverse
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H r d δ s t : ℝ} {w k : ℂ}

variable (hH : 0 < H) (hr : 0 < r)

theorem first (hR : r < H) (hk : r < k.re) (hw : ‖w‖ ≤ r) (hn : w.re ≠ 0) :
    DifferentiableAt ℂ (fun v => side D M y i j B ξ η hH hr v k) w := by
  have h₀ := (neg_le_abs w.re).trans ((Complex.abs_re_le_norm w).trans hw)
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · have hδ := half_pos (neg_pos.mpr h₁)
    have ha := E_apply (R := R) (g := fun v => k + v) (f := fun _ => η) (w := w)
      (by fun_prop) (differentiableAt_const _) (by rw [Complex.add_re]; linarith only [h₀,hk])
    have hb := E_apply (R := R) (g := fun v => -v - ↑(-w.re/2)) (w := w) (by fun_prop)
      ((D.gap M y i j hδ hr).differentiableAt.comp w ha)
      (by simpa using sub_pos.mpr (half_lt_self (neg_pos.mpr h₁)))
    have hc := E_apply (R := R) (g := fun v => H + v) (w := w) (by fun_prop)
      (B.differentiableAt.comp w hb)
      (by rw [Complex.add_re, Complex.ofReal_re]; linarith only [h₀,hR])
    have hd : DifferentiableAt ℂ (fun v => left D M y i j B ξ η H hr hδ v k) w :=
      (innerSL ℂ ξ).differentiableAt.comp w hc
    apply hd.congr_of_eventuallyEq
    filter_upwards [(Complex.continuous_re.neg.continuousAt (x := w)).eventually
      (lt_mem_nhds (half_lt_self (neg_pos.mpr h₁)))] with v hv
    exact side_left D M y i j B ξ η hH hr hδ hv.le k
  · have hδ := half_pos h₁
    have ha := E_apply (R := R) (g := fun v => v - ↑(w.re/2))
      (f := fun _ => B (E R (k + r) η)) (w := w)
      (by fun_prop) (differentiableAt_const _) (by simpa using sub_pos.mpr (half_lt_self h₁))
    have hd : DifferentiableAt ℂ (fun v => right D M y i j B ξ η hH r hδ v k) w :=
      (innerSL ℂ ξ).differentiableAt.comp w ((D.gap M y i j hH hδ).differentiableAt.comp w ha)
    apply hd.congr_of_eventuallyEq
    filter_upwards [(Complex.continuous_re.continuousAt (x := w)).eventually
      (lt_mem_nhds (half_lt_self h₁))] with v hv
    exact side_right D M y i j B ξ η hH hr hδ hv.le k

theorem second (hw : ‖w‖ ≤ r) (hn : w.re ≠ 0) (hk : r < k.re) :
    DifferentiableAt ℂ (side D M y i j B ξ η hH hr w) k := by
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · have hδ := neg_pos.mpr h₁
    have h₀ := (neg_le_abs w.re).trans ((Complex.abs_re_le_norm w).trans hw)
    have ha := E_apply (R := R) (g := fun u => u + w) (f := fun _ => η) (w := k)
      (by fun_prop) (differentiableAt_const _) (by rw [Complex.add_re]; linarith only [h₀,hk])
    have hb := (D.gap M y i j hδ hr).differentiableAt.comp k ha
    have hc := (E R (-w - ↑(-w.re))).differentiableAt.comp k hb
    have hd := (E R (H+w)).differentiableAt.comp k (B.differentiableAt.comp k hc)
    rw [show side D M y i j B ξ η hH hr w = left D M y i j B ξ η H hr hδ w from
      funext (side_left D M y i j B ξ η hH hr hδ le_rfl)]
    exact (innerSL ℂ ξ).differentiableAt.comp k hd
  · have ha := E_apply (R := R) (g := fun u => u + r) (f := fun _ => η) (w := k)
      (by fun_prop) (differentiableAt_const _)
      (by rw [Complex.add_re,Complex.ofReal_re]; linarith only [hr,hk])
    have hb := (E R (w - w.re)).differentiableAt.comp k (B.differentiableAt.comp k ha)
    rw [show side D M y i j B ξ η hH hr w = right D M y i j B ξ η hH r h₁ w from
      funext (side_right D M y i j B ξ η hH hr h₁ le_rfl)]
    exact (innerSL ℂ ξ).differentiableAt.comp k ((D.gap M y i j hH h₁).differentiableAt.comp k hb)

theorem regular (hR : r < H) (hd : r < d)
    (hg : ∀ K : ℝ, r < K → ∃ F, Glued D M y i j B ξ η hH (K+r) d F) :
    ∃ G : ℂ × ℂ → ℂ, ContinuousOn G {q | ‖q.1‖ < r ∧ r < q.2.re} ∧
      ∀ w k : ℂ, ‖w‖ < r → w.re ≠ 0 → r < k.re →
        G (w,k) = side D M y i j B ξ η hH hr w k := by
  have hc : ∀ k : ℂ, r < k.re →
      ContinuousOn (fun w => side D M y i j B ξ η hH hr w k) {w | ‖w‖ ≤ r ∧ w.re ≠ 0} :=
    fun _ hk _ hw => (first D M y i j B ξ η hH hr hR hk hw.1 hw.2).continuousAt.continuousWithinAt
  have he : ∀ K : ℝ, r < K → ∃ F : ℂ → ℂ, ContinuousOn F (Metric.closedBall 0 r) ∧
      DifferentiableOn ℂ F (Metric.ball 0 r) ∧
      ∀ w : ℂ, ‖w‖ ≤ r → w.re ≠ 0 → F w = side D M y i j B ξ η hH hr w K := by
    intro K hk
    obtain ⟨F,hF⟩ := hg K hk
    have hs : Metric.closedBall (0 : ℂ) r ⊆ strip d := by
      intro v hv
      exact (Complex.abs_im_le_norm v).trans_lt
        ((show ‖v‖ ≤ r by simpa using hv).trans_lt hd)
    exact ⟨F, (hF.hol.mono hs).continuousOn, hF.hol.mono (Metric.ball_subset_closedBall.trans hs),
      fun _ hw hn => side_real D M y i j B ξ η hH hr hk hd hR hF hw hn⟩
  obtain ⟨G,hG,hF,_⟩ := Glue.extend hr hc
    (fun _ hw hn _ hk => (second D M y i j B ξ η hH hr hw hn hk).differentiableWithinAt)
    (fun _ k hw hn _ => side_bound D M y i j B ξ η hH hr hR.le hw hn k) he
  exact ⟨G,hG,hF⟩

end StressTensor.IsingIII.RealTime.Boundary
end
