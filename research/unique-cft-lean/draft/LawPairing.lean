module

public import UniqueCFT.Conformal.Pressure.Opening.Regular
public import UniqueCFT.Conformal.Pressure.Variation.ChartJoin
public import UniqueCFT.Entropy.Pulse.Variation.Enclosed
public import UniqueCFT.Entropy.Pulse.Variation.Paired
public import UniqueCFT.Conformal.Strict.Result
public import UniqueCFT.Conformal.Pressure.AffineReverse

/-! A common exact split for the two physical placements. The
choice of the regular boxes is made once, independently of either
affine background, before removing the segment remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {R h τ k : ℝ} {u : Frames G.net G.vacuum h τ k} {c : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k}

theorem paired (C : CutData K.system) (v : Vacuum G.vacuum) (p : ThinPlane G)
    (hc : IsolatedCost G.vacuum (planeNet G.net)) (ha : AffinePrices G)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      σ.StableOn V → Nonempty (CompactTests G.net V))
    (hsp : TypeI.LocalSplit (planeNet G.net)) (hth : TypeI.ThickDual (planeNet G.net))
    (hcap : ∀ w : Path, CapSeams G.net (2*R) (duration h w))
    (d : Rejoins c V s) (D : RailSchedule G.net G.vacuum R) (hs : Segments d D v)
    (cut : ∀ {b w W : ℝ} {g f : Profile} {A A' B : Set Point},
      Window b g f A A' B → (spatialGain G.vacuum).Represents G.vacuum →
      HorizontalRemoval G.net → Sweep.PlanarRigid G.vacuum (planeNet G.net) →
      Propagates G.net → (∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
        σ.StableOn V → Nonempty (CompactTests G.net V)) →
      TypeI.LocalSplit (planeNet G.net) → TypeI.ThickDual (planeNet G.net) →
      AffinePrices G → Slice.Enclosed A → w ∈ Ioo b (2*b) → W ∈ Ioo (64*b) (128*b) →
      G.net.alg (develop (Geometry.Pulse.Short.box w)) = Aperture.piece G.net w 0 →
      ClosedOver (G.net.alg (develop (Geometry.Pulse.Short.box W \
        closure (Geometry.Pulse.Short.box w)))) (Aperture.piece G.net w 0) →
      chargeAt G.vacuum (G.net.alg (opposite g))
        (G.net.alg (develop (Geometry.Pulse.Short.box W))).commutant (Aperture.piece G.net w 0) ≠ ⊤ →
      join (G.net.alg (opposite g)) (G.net.alg B) = (G.net.alg A).commutant →
      join (G.net.alg (opposite (g+f))) (G.net.alg B) = (G.net.alg A').commutant →
      join (G.net.alg A) (G.net.alg B) = G.net.cut g →
      Apart (G.net.alg A) (G.net.alg B) →
      Sliced G.net G.vacuum w g f A A' B) :
    Paired G.net G.vacuum s := by
  intro l p₀ q r l' r' he hw hw' m n i x c w t _ heq b b'
  obtain ⟨a,ha',W,hW,hbox,hcore,hfee⟩ := p.regular C v hh hr hc b.window.small.pos
  have hA := enclosed_view he hw m i x c b.positive
  obtain ⟨h₀,h₁,hj,hb⟩ := b.joins K C d D v hs (hcap _) heq
  obtain ⟨h₀',h₁',hj',hb'⟩ := b'.joins K C d D v hs (hcap _) heq
  refine ⟨a,ha',?_,?_⟩
  · exact cut b.window (spatialRepresents v.unit) hh hr hp hct hsp hth ha hA ha' hW
      hbox hcore (hfee b.window.remote) h₀ h₁ hj hb
  · exact cut b'.window (spatialRepresents v.unit) hh hr hp hct hsp hth ha hA ha' hW
      hbox hcore (hfee b'.window.remote) h₀' h₁' hj' hb'

end UniqueCFT.Entropy.Pulse.Variation
end
