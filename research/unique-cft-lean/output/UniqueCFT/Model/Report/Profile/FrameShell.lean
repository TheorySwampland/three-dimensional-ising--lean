module

public import UniqueCFT.Model.Report.Profile.FrameSection
public import UniqueCFT.Model.Report.Profile.Levels
public import UniqueCFT.Lattice.Report.Profile.RelabelLimit

/-! The physical third-level pair has exact spin and cubic covariance.
No choice of a symmetric lift of the marker is needed. On the common
fixed subspace the entire logarithmic shell belongs to that subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Lift Null Spatial
open _root_.UniqueCFT.Radial (level mirror mirror_origin mirror_twice mirror_zero)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open Rigidity.Profile (coupling radialCut)
open Rigidity.Ward (annulus)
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

theorem motion_of_included (z : Frame A hμ hcf 3)
    (hz : levelInclude hμ hcf A 3 (levelProject hμ hcf A 3 (coord A hμ hcf 3 z)) =
      coord A hμ hcf 3 z) (g : Generator) : motion g z = z := by
  apply (coord A hμ hcf 3).injective
  rw [coord_motion,← hz,PairMarker.included_fixed hμ hcf]

theorem label_forward (M : MenuAction Cube.action P.menu)
    (g : Generator) (b k : ℕ) (z : Site) :
    (mirror (normal g)).motion (Rigidity.Profile.site b k z) =
      Rigidity.Profile.site b k ((label M g).site z) := by
  cases g with
  | parity => exact mirror_origin _
  | single i =>
    have hh := (Cube.action.motion (Cube.axisReflection i)).site_point b k z
    rw [Cube.axisReflection_rigid] at hh
    exact hh
  | exchange i j _ =>
    have hh := (Cube.action.motion (Cube.exchange i j)).site_point b k z
    rw [Cube.exchange_rigid] at hh
    exact hh

variable [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (M : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

include hq hc ho hspin hact

theorem critical_motion (d : ℝ) (g : Generator) (z : Point 2) (hz : z ≠ 0)
    (x y : Frame A hμ hcf 3) :
    let G := Rigidity.Profile.kernel n (coupling (transfer F 3) (transfer F 3) (transfer F d))
      (levelPair F 3 3 d)
    motion g (G z x y) = G ((mirror (normal g)).motion z) (motion g x) (motion g y) := by
  intro G
  have S := critical_solved hq hc (Arc.report_matches B D q) ho hs hk hf
  have h₀ (u : Point 2) (hu : u ≠ 0) : (mirror (normal g)).motion u ≠ 0 :=
    fun he => hu ((mirror _).motion.injective (he.trans (mirror_zero _).symm))
  have hT := transfer_motion F hq hc ho M hspin hact 3 g
  have hP := transfer_motion F hq hc ho M hspin hact d g
  have hl (f) :
      (coord A hμ hcf d).symm.toLinearMap ((F.marker d).L ((label M g).reading.baseChange A f)) =
        motion g ((coord A hμ hcf d).symm.toLinearMap ((F.marker d).L f)) := by
    rw [(family_motion F hq hc ho M hspin hact d g).1]
    rfl
  have hj (v : Frame A hμ hcf 3) : (label M g).reading.baseChange A (input F 3 v) -
      input F 3 (motion g v) ∈ Resampling.extended B w a q := by
    rw [input_apply,input_apply,coord_motion]
    exact F.generator_section M ho hc hspin hact S g _
  have ht := kernel_motion (H := ↥(level hcf.1 d)) (L := (F.marker d).L)
    (D := (coord A hμ hcf d).symm.toLinearMap) (J := input F 3)
    (critical_pair F hq hc (Arc.report_matches B D q) ho 3 3 d)
    (F.continuous d) (F.annihilates d) hc (label M g) (mirror (normal g)).motion
    (motion g) (motion g) (label_forward M g n) (mirror _).motion.continuous h₀ hT hP hl hj (h₀ z hz) x y
  rw [mirror_twice] at ht
  exact ht

theorem critical_shell (x y : Frame A hμ hcf 3)
    (hx : ∀ g, motion g x = x) (hy : ∀ g, motion g y = y) (t : ℝ) :
    let f := fun z => Rigidity.Profile.kernel n
      (coupling (transfer F 3) (transfer F 3) (transfer F 3)) (levelPair F 3 3 3) z x y
    let u := coord A hμ hcf 3 (annulus radialCut f t)
    levelInclude hμ hcf A 3 (levelProject hμ hcf A 3 u) = u := by
  intro f u
  have := FiniteDimensional.completeSpace ℝ (Frame A hμ hcf 3)
  have hpair := critical_pair F hq hc (Arc.report_matches B D q) ho 3 3 3
  have hv : ContinuousOn f {z | z ≠ 0} := by
    have hu := hpair.smooth.continuousOn.mono (show {z | z ≠ 0} ⊆
      (Rigidity.Profile.radial (Fin 3)).region from fun _ hz => norm_pos_iff.mpr hz)
    exact (hu.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine annulus_fixed f hv ?_ t
  intro g z hz
  have he := critical_motion F hq hc ho M hspin hact 3 g z hz x y
  rw [hx,hy] at he
  exact he

end UniqueCFT.Report.Profile.Frame
end
