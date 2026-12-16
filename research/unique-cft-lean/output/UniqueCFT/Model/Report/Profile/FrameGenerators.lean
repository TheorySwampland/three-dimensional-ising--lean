module

public import UniqueCFT.Model.Report.Profile.FrameMotion
public import UniqueCFT.Model.Report.Spatial.Kernel

/-! Generate the symmetries of the limiting shell from the spin and
cubic motions on the physical alphabet of the lattice table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Arc Null Spatial
open _root_.UniqueCFT.Radial (level axis mirror mirror_origin mirror_zero)
open Rigidity.Profile (Scheme coupling radialCut)
open Rigidity.Ward (annulus)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {P : Protocol ν p} (M : MenuAction Cube.action P.menu)

def label : Generator → Relabel P.menu.A
  | .parity => Relabel.spin P.menu.flip P.menu.involutive
  | .single i => Cube.action.relabel M.act (Cube.axisReflection i)
  | .exchange i j _ => Cube.action.relabel M.act (Cube.exchange i j)

theorem label_site (g : Generator) (b n : ℕ) (z : Site) :
    (mirror (normal g)).motion (Rigidity.Profile.site b n z) =
      Rigidity.Profile.site b n ((label M g).site.symm z) := by
  cases g with
  | parity => exact mirror_origin _
  | single i => exact Motion.site_mirror _ (Cube.axisReflection_rigid i) b n z
  | exchange i j _ => exact Motion.site_mirror _ (Cube.exchange_rigid i j) b n z

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : Local A P.menu.A →ₗ[A] Mark A ↥(level hcf.1 d)}
    {J : V →ₗ[ℝ] Local A P.menu.A} {U : W →ₗ[ℝ] Local A P.menu.A}
    {X : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {b : ℕ}
    {F : Frame A hμ hcf d ≃L[ℝ] Frame A hμ hcf d}

theorem marked_shell (h : Scheme b (Rigidity.Profile.radial (Fin 3)) (coupling X E F)
      (table L (coord A hμ hcf d).symm.toLinearMap J U))
    (hF : ∀ g z, motion g (F z) = F (motion g z))
    (hL : ∀ g x, L ((label M g).reading.baseChange A x) =
      (levelAction hμ hcf d g).baseChange A (L x))
    (hJ : ∀ g v, (label M g).reading.baseChange A (J v) = J v)
    (hU : ∀ g w, (label M g).reading.baseChange A (U w) = U w)
    (v : V) (w : W) (t : ℝ) :
    let f := fun z => Rigidity.Profile.kernel b (coupling X E F)
      (table L (coord A hμ hcf d).symm.toLinearMap J U) z v w
    let x := coord A hμ hcf d (annulus radialCut f t)
    levelInclude hμ hcf A d (levelProject hμ hcf A d x) = x := by
  intro f x
  have := FiniteDimensional.completeSpace ℝ (Frame A hμ hcf d)
  have hf : ContinuousOn f {z | z ≠ 0} := by
    have hc := h.smooth.continuousOn.mono (show {z | z ≠ 0} ⊆
      (Rigidity.Profile.radial (Fin 3)).region from fun _ hz => norm_pos_iff.mpr hz)
    exact (hc.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine annulus_fixed f hf ?_ t
  intro g z hz
  have h₀ (u : Point 2) (hu : u ≠ 0) : (mirror (normal g)).motion u ≠ 0 :=
    fun he => hu ((mirror _).motion.injective (he.trans (mirror_zero _).symm))
  have hl (y) : (coord A hμ hcf d).symm.toLinearMap (L ((label M g).reading.baseChange A y)) =
      motion g ((coord A hμ hcf d).symm.toLinearMap (L y)) := by
    rw [hL]
    rfl
  exact (relabel_kernel h (label M g) (mirror (normal g)).motion (motion g)
    (label_site M g b) (mirror _).motion.continuous h₀ (hF g) hl (hJ g) (hU g) hz v w).symm

end UniqueCFT.Report.Profile.Frame
end
