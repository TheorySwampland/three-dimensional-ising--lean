module

public import UniqueCFT.Conformal.Pressure.ThinFrame
public import UniqueCFT.Entropy.Pulse.ThinRange
import Mathlib.Tactic.Linarith

/-!
# Conditional price of two separated openings on a boosted plane

The second opening can have components on either side of the first.
The intrinsic widths of the open windows vary freely and may touch
the wedge horizon. Only the null height and transverse gap enter.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Sweep Set Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {t D a b δ : ℝ}
    {ι : Type*} {l : Filter ι} {X Y : ι → VonNeumannAlgebra H}

/-- A detector in an open patch at null height between zero and `D`.
The open patch itself is described in its inertial coordinates. -/
def InTilt (N : Net H) (ht : 0 < t) (D : ℝ) (I : Set ℝ) (A : VonNeumannAlgebra H) : Prop :=
  ∃ W : Set ℂ, IsOpen W ∧ A ≤ chartNet N (tilt ht 0) W ∧
    ∀ z ∈ W, z.re ∈ I ∧ 0 < z.im ∧ z.im < t*D

/-- Both components may be nonempty, even with a uniform positive
gap from the central window. -/
def flanks (a b δ : ℝ) : Set ℝ := Iic (a-δ) ∪ Ici (b+δ)

structure SeparatedTilt (N : Net H) (l : Filter ι) (X Y : ι → VonNeumannAlgebra H) where
  a : ℝ
  b : ℝ
  δ : ℝ
  D : ℝ
  r : ι → ℝ
  ordered : a ≤ b
  gap : 0 < δ
  height : 0 < D
  pos : ∀ i, 0 < r i
  limit : Tendsto r l (𝓝 0)
  inside : ∀ᶠ i in l, InTilt N (pos i) D (Icc a b) (X i)
  outside : ∀ᶠ i in l, InTilt N (pos i) D (flanks a b δ) (Y i)

theorem InTilt.subset (K : Kinematics G) {ht : 0 < t} {I : Set ℝ}
    {A : VonNeumannAlgebra H} (h : InTilt G.net ht D I A) (x : ℝ) {W : Set ℂ}
    (hw : ∀ z : ℂ, z.re+x ∈ I → 0 < z.im → z.im < t*D → z ∈ W) :
    A ≤ conjugate (ThinFrame.motion K x t) (planeNet G.net W) := by
  obtain ⟨U,ho,ha,hu⟩ := h
  rw [← ThinFrame.window K x ht ho] at ha
  refine ha.trans (conjugate_mono _ (planeNet_monotone _ ?_))
  intro z hz
  obtain ⟨hi,hp,hb⟩ := hu (z + (x:ℂ)) hz
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hi hp hb
  exact hw z hi hp hb

namespace SeparatedTilt

theorem tendsto_of_range (d : SeparatedTilt G.net l X Y) (K : Kinematics G)
    (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinRange G.vacuum (planeNet G.net)) :
    Tendsto (fun i => chargeAt G.vacuum (G.net.cut 0).commutant
      (join (G.net.cut 0).commutant (X i)) (Y i)) l (𝓝 0) := by
  have hm : 0 < d.δ/4 := by linarith only [d.gap]
  have hl : 2*(d.δ/4) < d.b-d.a+d.δ := by linarith only [d.ordered,d.gap]
  have he : Tendsto (fun i => d.r i*d.D) l (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using d.limit.mul_const d.D,
      Eventually.of_forall fun i => mul_pos (d.pos i) d.height⟩
  refine h.tendsto_motion v hp hm hl he
    (fun i => ThinFrame.motion K (d.a-d.δ/2) (d.r i))
    (fun _ => ThinFrame.fixed _ _ _) (fun i => ThinFrame.exterior K _ (d.pos i)) ?_ ?_
  · filter_upwards [d.inside] with i hi
    apply hi.subset K
    rintro z ⟨h₁,h₂⟩ hz hz'
    exact ⟨by linarith only [h₁,d.gap],by linarith only [h₂,d.gap],hz,hz'⟩
  · filter_upwards [d.outside] with i hi
    apply hi.subset K
    intro z hs hz hz'
    refine ⟨?_,hz,hz'⟩
    rcases hs with h₁ | h₂
    · left
      rw [mem_Iic] at h₁
      linarith only [h₁,d.gap]
    · right
      rw [mem_Ici] at h₂
      linarith only [h₂,d.gap]

theorem tendsto (d : SeparatedTilt G.net l X Y) (K : Kinematics G)
    (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinControl G.vacuum (planeNet G.net)) :
    Tendsto (fun i => chargeAt G.vacuum (G.net.cut 0).commutant
      (join (G.net.cut 0).commutant (X i)) (Y i)) l (𝓝 0) :=
  d.tendsto_of_range K v hp h.range

theorem tendsto_reflected_of_range (d : SeparatedTilt G.net l
    (fun i => (mirror G.base).image (X i)) (fun i => (mirror G.base).image (Y i)))
    (K : Kinematics G) (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinRange G.vacuum (planeNet G.net)) :
    Tendsto (fun i => chargeAt G.vacuum (G.net.cut 0)
      (join (G.net.cut 0) (X i)) (Y i)) l (𝓝 0) := by
  apply tendsto_reflected_pair v.unit (mirror G.base)
    (UniqueCFT.Modular.modularConjugation_vacuum G.base.1 G.base.2)
  have he : (mirror G.base).image (G.net.cut 0) = (G.net.cut 0).commutant :=
    UniqueCFT.Modular.conjugation_image G.base.1 G.base.2
  rw [he]
  exact d.tendsto_of_range K v hp h

theorem tendsto_reflected (d : SeparatedTilt G.net l
    (fun i => (mirror G.base).image (X i)) (fun i => (mirror G.base).image (Y i)))
    (K : Kinematics G) (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinControl G.vacuum (planeNet G.net)) :
    Tendsto (fun i => chargeAt G.vacuum (G.net.cut 0)
      (join (G.net.cut 0) (X i)) (Y i)) l (𝓝 0) :=
  d.tendsto_reflected_of_range K v hp h.range

end SeparatedTilt
end UniqueCFT.Entropy.Pulse
end
