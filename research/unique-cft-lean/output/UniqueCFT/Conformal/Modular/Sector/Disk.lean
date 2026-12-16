module

public import UniqueCFT.Conformal.Modular.Sector.WingLimit
public import UniqueCFT.Conformal.Modular.Sector.WingArm
public import UniqueCFT.Conformal.Modular.Sector.OpeningRate
public import UniqueCFT.Geometry.Sector.WingSlice

/-! A single pair of physical trials suffices for all four corners.
The length is chosen from the trimmed profile before the speed sequence.
Each of the four domains uses the very same strict spacelike sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Pulse Geometry.Sector Geometry.Sector.Wing
open UniqueCFT.Modular.Inclusion Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Sweep (CircleCover)
open Filter MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {T : Translation H}

/-- At saturation, the finite-arm comparison implies the geometric disk law.
The approximation inputs concern only the disk and the developed wings. -/
theorem diskLaw_of_arms (v : Vacuum G.vacuum) (hp : Propagates G.net)
    (ht : T.Covariant G.net.alg) (hv : ∀ d, T.op d G.vacuum = G.vacuum)
    (hc : ∀ R, CircleCover (planeNet G.net) R)
    (hd : ∀ R, Nonempty (CompactTests G.net (disk R)))
    (hu : ∀ R, ∃ u : Motion H, u G.vacuum = G.vacuum ∧
      ∀ V, IsOpen V → conjugate u (G.net.alg V) = G.net.alg (turn R '' V))
    (ha : ∀ R f {F : Profile}, Fits 1 1 0 F →
      ∀ i, Approximable (armAlg G.net R f F i))
    (hz : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), OpeningRate G R) : DiskLaw G := by
  apply diskLaw_of_opening
  intro F hf htr
  rw [ae_restrict_iff' measurableSet_Ioi] at hz
  have h₁ := unitRoof_fit.paired hf
  have h₂ := hf.paired unitRoof_fit
  filter_upwards [hz,ae_regular G hf,ae_regular G h₁,ae_regular G h₂,
    ae_regular G unitRoof_fit] with R hs hreg hreg₁ hreg₂ hreg₀
  intro hR r hr
  obtain ⟨L,hL,hcvr⟩ := exists_length hR htr
  obtain ⟨k,hk,hl,hg,_⟩ := hs hR L hL
  choose f hflat hcap using fun j => exists_slice hR hL (hk j).2
  have sw (j : ℕ) : Swept R L (k j) (f j) := ⟨hflat j,hcap j⟩
  have pa (j : ℕ) := armPair_of_wings hp hf (hk j).2
    ((sw j).graph hcvr (hk j).1 (hk j).2)
    ((sw j).wing_subset hcvr hR hL (hk j).1 (hk j).2) (ha R (f j) hf)
  obtain ⟨u,hu',hm⟩ := hu R
  have limit (J : Profile) (hj : Fits 1 1 0 J) (hj' : Trimmed 1 1 0 J) (hle : F ≤ J)
      (hjreg : Table.RightRegular (fun t => G.net.alg (sector ((2*t)⁻¹ • J) (2*t))) R) :=
    body_converges hj hj' hR hjreg hp (hc R) ht hv hu' hm (hcvr.mono hle)
      (fun j => (hk j).1) (fun j => (hk j).2) hl sw
      (fun j => (pa j).standard_body hR hL.le hle)
  refine opening_of_arms v hR hL.le (hd R).some hu' pa hg
    (limit F hf htr le_rfl hreg) ?_ ?_ ?_ hr
  · simpa only [body_right] using
      limit _ h₁ (unitRoof_trimmed.paired htr) (le_pair_right hf) hreg₁
  · simpa only [body_left] using
      limit _ h₂ (htr.paired unitRoof_trimmed) (le_pair_left hf) hreg₂
  simpa only [body_roof] using limit unitRoof unitRoof_fit unitRoof_trimmed hf.upper hreg₀

end UniqueCFT.Modular.Sector
end
