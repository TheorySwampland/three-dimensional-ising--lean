module

public import UniqueCFT.Model.Loop.Restore
public import UniqueCFT.Model.Loop.Frame
public import UniqueCFT.Lattice.Curve.Turn

/-! Transfer on a finite tree of geometric cuts. One common physical
sequence is used at every disk. Turning a cut over uses the observable
on the actual complementary region, including when it is unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open Entropy.Sweep.Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {B U V X : Set ℂ}

private theorem reverse_wings
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} (he : ExactUnions M B U V) : ExactUnions M B V U :=
  ⟨he.base,he.right,he.left,by rw [union_right_comm]; exact he.full⟩

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem exact_change_base (hw : GeneralWindows B U V) (ho : IsOpen X) (hs : OffSeam X B)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V) :
    ExactUnions (planeNet (completedGround hμ hR).net) X U V :=
  ⟨off_seam_exact hμ hR ho hw.base hs he.base,
    off_seam_exact hμ hR (ho.union hw.left) (hw.base.union hw.left)
      (hs.union (.refl _)) he.left,
    off_seam_exact hμ hR (ho.union hw.right) (hw.base.union hw.right)
      (hs.union (.refl _)) he.right,
    off_seam_exact hμ hR ((ho.union hw.left).union hw.right) ((hw.base.union hw.left).union hw.right)
      ((hs.union (.refl _)).union (.refl _)) he.full⟩

theorem transfer_change_base (hb : IsOpen B) (ho : IsOpen X) (hs : OffSeam X B)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) X U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  refine ht.converges.congr (.of_forall fun _ =>
    hs.conditional_eq (.refl _) (.refl _) _ (exp_pos _)) ?_
  rw [charge,charge,off_seam hμ hR ho hb hs]

theorem swap_general (hw : GeneralWindows B U V)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) B V U := by
  have m := completed_local hμ hR
  have v := vacuum_information R
  refine ht.converges.congr (.of_forall fun n => reading_symm _ _ _ _ _) ?_
  exact PulseWord.Algebra.FiniteChain.symmetric v.finite v.unit (PulseWord.Algebra.adjoins _)
    (m.matrix _ hw.left hw.left_bound) (m.matrix _ hw.right hw.right_bound)
    (m.locality hw.base_left.symm) (m.locality hw.gap) (m.locality hw.base_right)

end GNS

namespace FixedArmLimit

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) (hα : 0 < α)

include h hα

theorem regular_inner
    (ht : RegularBridge (AtRadius ν t (GNS.unitContact hμ hR))
      (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)) B U V)
    (hb : CurveCover (frontier B)) (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hw : GeneralWindows (interior B) (interior U) (interior V))
    (he : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior B) (interior U) (interior V)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (interior B) (interior U) (interior V) := by
  induction ht with
  | @terminal B U V θ d r hr ha e hl hq =>
    subst B
    have ho : IsOpen (frame θ d ⁻¹' Metric.ball 0 r) :=
      Metric.isOpen_ball.preimage (frame_isometry θ d).continuous
    rw [ho.interior_eq] at he ⊢
    rw [mul_comm (3:ℝ) r] at hl hq
    exact h.frame_pieces hα hr ha (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 3)
      θ d isOpen_interior isOpen_interior (interior_subset.trans hl) (interior_subset.trans hq)
      hw.left_curve hw.right_curve he.left he.right
  | swap _ ih => exact GNS.swap_general hμ hR hw.symm (ih hb hv hu hw.symm (reverse_wings he))
  | @turn B U V _ _ _ hs _ ih =>
    have hD : IsOpen (closure (U ∪ B ∪ V))ᶜ := isClosed_closure.isOpen_compl
    have hc : CurveCover (frontier (closure (U ∪ B ∪ V))ᶜ) := by
      rw [frontier_compl]
      exact hs.mono frontier_closure_subset
    have hS := turn_seam hb hu hv
    have hW := hw.reverse.smaller hD hc turn_subset hS
    have hE := GNS.exact_change_base hμ hR hw.reverse hD hS (GNS.exact_reverse hμ hR hw he)
    have hT := ih hc hu hv
    rw [hD.interior_eq] at hT
    exact GNS.reverse_transfer hμ hR hw he
      (GNS.transfer_change_base hμ hR hw.reverse.base hD hS (hT hW hE))
  | split g hg hh hs hr had child ih =>
    have hc k hk := (child k hk).windows (hr.base k hk).2
      (hr.piece false k hk).2 (hr.piece true k hk).2
    apply h.restore_inner hg hh hs hr had hb hu hv hw hc
    intro k hk
    exact ih k hk (hr.base k hk).1 (hr.piece false k hk).1 (hr.piece true k hk).1
      ((hc k hk).general ((hr.base k hk).1.mono frontier_interior_subset)
        ((hr.piece false k hk).1.mono frontier_interior_subset)
        ((hr.piece true k hk).1.mono frontier_interior_subset))
      ((show Gate.Conditions _ _ g.inner _ _ _ from had).groups.group k hk)

theorem regular_transfer (hw : Windows B U V) (hb : CurveCover (frontier B))
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V)
    (ht : RegularBridge (AtRadius ν t (GNS.unitContact hμ hR))
      (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have hl := h.regular_inner hα ht hb hu hv
  rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq] at hl
  exact hl (hw.general hb hu hv) he

end FixedArmLimit
end UniqueCFT
end
