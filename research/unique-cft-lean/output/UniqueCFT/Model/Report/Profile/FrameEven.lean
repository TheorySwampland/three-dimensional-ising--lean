module

public import UniqueCFT.Model.Report.Profile.FrameShell
public import UniqueCFT.Model.Report.Profile.ChannelLevel
import Mathlib.Tactic.FinCases

/-! The spin-even part of every physical energy level at most two
is also invariant under space inversion. For scalar inputs this
forces the full finite-ring two-channel kernel to be even. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Lift Null Spatial
open _root_.UniqueCFT.Radial (level mirror mirror_origin mirror_axis axis invert_axis mirror_zero)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}

private theorem fixed_triple {V : Type} [AddCommGroup V] [Module ℝ V] {H : Submodule ℝ V}
    (S U Y W : Module.End ℝ H)
    (he : ∀ x, S x = x → U (Y (W x)) = x)
    (u : A ⊗[ℝ] ↥H) (hu : S.baseChange A u = u) :
    U.baseChange A (Y.baseChange A (W.baseChange A u)) = u := by
  apply sub_eq_zero.mp
  refine coefficient_ext _ fun l => ?_
  rw [map_sub,sub_eq_zero,coefficient_baseChange,coefficient_baseChange,coefficient_baseChange]
  refine he _ ?_
  rw [← coefficient_baseChange l S u,hu]

theorem spin_even_triple {d : ℝ} (hd : d ≤ 2) (u : Frame A hμ hcf d)
    (hu : motion .parity u = u) :
    motion (.single 0) (motion (.single 1) (motion (.single 2) u)) = u := by
  apply (coord A hμ hcf d).injective
  rw [coord_motion,coord_motion,coord_motion]
  have hs := congrArg (coord A hμ hcf d) hu
  rw [coord_motion] at hs
  refine fixed_triple (H := level hcf.1 d) (levelAction hμ hcf d .parity)
    (levelAction hμ hcf d (.single 0)) (levelAction hμ hcf d (.single 1))
    (levelAction hμ hcf d (.single 2)) ?_ _ hs
  intro x hx
  have hv := odd_projection hμ hcf hd x (congrArg Subtype.val hx)
  have hI : levelInvert hμ hcf d x = x := (sub_eq_zero.mp hv).symm
  have hI' : _root_.UniqueCFT.Radial.invert hμ x.val = x.val := congrArg Subtype.val hI
  exact Subtype.ext ((invert_axis hμ x.val).trans hI')

theorem triple_space (x : Point 2) :
    (mirror (axis 0)).motion ((mirror (axis 1)).motion ((mirror (axis 2)).motion x)) = -x := by
  funext i
  rw [mirror_axis,mirror_axis,mirror_axis,Pi.neg_apply]
  fin_cases i <;> norm_num

variable [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (M : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

include hq hc ho hspin hact

theorem critical_even_le {d : ℝ} (hd : d ≤ 2) (x y : Frame A hμ hcf 3)
    (hx : ∀ g, motion g x = x) (hy : ∀ g, motion g y = y) (z : Point 2) :
    channelKernel F d (-z) x y = channelKernel F d z x y := by
  by_cases hz : z = 0
  · rw [hz,neg_zero]
  have ht (g : Generator) (w : Point 2) (hw : w ≠ 0) :
      motion g (channelKernel F d w x y) =
        channelKernel F d ((mirror (normal g)).motion w) x y := by
    have he := critical_motion F hq hc ho M hspin hact d g w hw x y
    rw [hx,hy] at he
    exact he
  have h₀ (i : Fin 3) {w : Point 2} (hw : w ≠ 0) : (mirror (axis i)).motion w ≠ 0 :=
    fun he => hw ((mirror _).motion.injective (he.trans (mirror_zero _).symm))
  have hp := ht .parity z hz
  rw [normal,mirror_origin] at hp
  have he := spin_even_triple hd _ hp
  have hr (i : Fin 3) (w : Point 2) (hw : w ≠ 0) :
      motion (.single i) (channelKernel F d w x y) = channelKernel F d
        ((mirror (axis i)).motion w) x y := ht (.single i) w hw
  rw [hr 2 _ hz,hr 1 _ (h₀ 2 hz),hr 0 _ (h₀ 1 (h₀ 2 hz)),triple_space] at he
  exact he

theorem critical_even (x y : Frame A hμ hcf 3)
    (hx : ∀ g, motion g x = x) (hy : ∀ g, motion g y = y) (z : Point 2) :
    channelKernel F 2 (-z) x y = channelKernel F 2 z x y :=
  critical_even_le F hq hc ho M hspin hact le_rfl x y hx hy z

end UniqueCFT.Report.Profile.Frame
end
