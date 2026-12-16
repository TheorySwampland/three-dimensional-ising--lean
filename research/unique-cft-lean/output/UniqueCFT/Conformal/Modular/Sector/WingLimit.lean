module

public import UniqueCFT.Conformal.Modular.Sector.Outer
public import UniqueCFT.Entropy.Sector.Wing
public import UniqueCFT.Geometry.Sector.WingCapture
public import UniqueCFT.Geometry.Sector.WingOuter
public import UniqueCFT.Geometry.Sector.WingShadow

/-! The two moving wings and the fixed disk converge to the
sector at every right-regular radius. The same moving slice works
for each partially opened profile whose wings it covers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.Sector.Wing Geometry.Pulse
open UniqueCFT.Modular.Inclusion Entropy.Pulse Entropy.Sweep Table Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {F : Profile} {R L : ℝ}
    {T : Translation H} {u : Motion H} {k : ℕ → ℝ} {f : ℕ → Slice}

theorem body_lower (hf : Fits 1 1 0 F) (htr : Trimmed 1 1 0 F) (hR : 0 < R)
    (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hturn : ∀ W, IsOpen W → conjugate u (N.alg W) = N.alg (turn R '' W))
    (hL : Wing.Covers R L F) (hk : ∀ j, 0 < k j) (hb : ∀ j, |k j| * R < 1)
    (hl : Tendsto k atTop (𝓝 R⁻¹)) (hg : ∀ j, Swept R L (k j) (f j)) :
    LocalLower N (sector ((2*R)⁻¹ • F) (2*R))
      (fun j => conjugate u (body N R (f j) F)) atTop := by
  intro p hp'
  obtain ⟨U,ho,hu,he⟩ := inner_shadow hR hf htr hl (f := f)
    (fun j q h₁ h₂ h₃ => (hg j).closed hL (hk j) (hb j) (p := q) ⟨h₁,h₂,h₃⟩)
    (fun j => (hg j).neg hR) hp'
  exact ⟨U,ho,hu,he.mono fun j h =>
    lower_turn hp hc hf ((hg j).graph hL (hk j) (hb j)) hturn h⟩

theorem body_upper (hf : Fits 1 1 0 F) (htr : Trimmed 1 1 0 F) (hR : 0 < R)
    (hp : Propagates N) (ht : T.Covariant N.alg)
    (hturn : ∀ W, IsOpen W → conjugate u (N.alg W) = N.alg (turn R '' W))
    (hL : Wing.Covers R L F) (hk : ∀ j, 0 < k j) (hb : ∀ j, |k j| * R < 1)
    (hl : Tendsto k atTop (𝓝 R⁻¹)) (hg : ∀ j, Swept R L (k j) (f j)) :
    ∃ d : ℕ → Point, Tendsto d atTop (𝓝 0) ∧ ∀ b : ℝ, R < b → ∀ᶠ j in atTop,
      conjugate (translation T (d j)) (conjugate u (body N R (f j) F)) ≤
        N.alg (sector ((2*b)⁻¹ • F) (2*b)) := by
  obtain ⟨d,hd,hs⟩ := Wing.outer hR hf htr
    (fun j => (mul_le_mul_of_nonneg_right (le_abs_self _) hR.le).trans_lt (hb j)) hl
  refine ⟨d,hd,fun b h => ?_⟩
  filter_upwards [hs b h] with j hj
  have ho := (isOpen_sector ((2*b)⁻¹ • F) (2*b)).preimage
    (show Continuous (fun p : Point => p + d j) from continuous_id.add continuous_const)
  have hu := upper_turn hp hf ((hg j).graph hL (hk j) (hb j)) hturn ho
    (image_subset_iff.mpr (fun p h => hj ⟨p,h,rfl⟩))
  refine (conjugate_mono (translation T (d j)) hu).trans ?_
  rw [translate_eq ht]
  exact N.mono (image_preimage_subset _ _)

theorem body_converges (hf : Fits 1 1 0 F) (htr : Trimmed 1 1 0 F) (hR : 0 < R)
    (hreg : RightRegular (fun t => G.net.alg (sector ((2*t)⁻¹ • F) (2*t))) R)
    (hp : Propagates G.net) (hc : CircleCover (planeNet G.net) R)
    (ht : T.Covariant G.net.alg) (hv : ∀ d, T.op d G.vacuum = G.vacuum)
    (hu : u G.vacuum = G.vacuum)
    (hturn : ∀ W, IsOpen W → conjugate u (G.net.alg W) = G.net.alg (turn R '' W))
    (hL : Wing.Covers R L F) (hk : ∀ j, 0 < k j) (hb : ∀ j, |k j| * R < 1)
    (hl : Tendsto k atTop (𝓝 R⁻¹)) (hg : ∀ j, Swept R L (k j) (f j))
    (hm : ∀ j, StandardAt (body G.net R (f j) F) G.vacuum) :
    Converges G.vacuum (fun j => conjugate u (body G.net R (f j) F))
      (G.net.alg (sector ((2*R)⁻¹ • F) (2*R))) := by
  have hi := body_lower hf htr hR hp hc hturn hL hk hb hl hg
  obtain ⟨d,hd,ho⟩ := body_upper hf htr hR hp ht hturn hL hk hb hl hg
  exact converges_of_outer hR hf hreg hv (fun j => (hm j).transport hu rfl) hi hd ho

end UniqueCFT.Modular.Sector
end
