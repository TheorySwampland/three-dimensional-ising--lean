module

public import UniqueCFT.Conformal.Diamond.GNS
public import UniqueCFT.Conformal.Diamond.Boost
public import UniqueCFT.Field.GNS.Smooth
public import UniqueCFT.Field.GNS.Convolution

/-! Ordinary field covariance on the actual GNS space. The spacetime
orbit of a single real test is differentiable by temperedness. The
vacuum smearing exchange then reduces both finite-motion identities
to changes of variables in a compact probability profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open MeasureTheory Filter
open scoped Topology

open scoped Classical in
/-- Extend compact smooth tests to the interface that also accepts
unbundled functions. The outside value is never used. -/
def bundleTest (f : Point 2 → ℝ) : RealTest := if h : LocalTest f then h.2.toSchwartzMap h.1 else 0

theorem bundleTest_apply {f : Point 2 → ℝ} (hf : LocalTest f) (x : Point 2) :
    bundleTest f x = f x := by
  rw [bundleTest, dite_eq_left hf]
  rfl

theorem bundleTest_eq {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    bundleTest f = f := SchwartzMap.ext (bundleTest_apply ⟨f.smooth', hf⟩)

variable (R : WightmanFamily 2)

/-- The translated field vacuum vector for an ordinary compact test. -/
def gnsTest (f : Point 2 → ℝ) (x : Point 2) : GNS.space R :=
  GNS.translation R x (GNS.one R (bundleTest f))

theorem gnsTest_zero {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    gnsTest R f 0 = GNS.one R f := by
  rw [gnsTest, bundleTest_eq hf, GNS.translation_zero, one_apply_eq_self]

theorem gnsTest_time {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    gnsTest R (shiftDerivative f time) 0 = GNS.one R (timeTest f) := by
  have h : LocalTest f := ⟨f.smooth', hf⟩
  have he : bundleTest (shiftDerivative f time) = timeTest f := by
    ext x
    rw [bundleTest_apply (h.shiftDerivative time), timeTest_apply]
  rw [gnsTest, he, GNS.translation_zero, one_apply_eq_self]

/-- The window and its complete translation differential, with only
the nontranslation generator readings still to be specified. -/
def gnsWindow (g : RealTest) (K : Point 2 → Point 2 → GNS.space R)
    (D : GNS.space R) (B : Fin 2 → GNS.space R) : Window (GNS.space R) where
  v := GNS.one R g
  U x := (GNS.translation R x).restrictScalars ℝ
  r := ⟨K, D, GNS.tangent R g, B⟩
  continuous := GNS.continuous_translation R
  isometry := GNS.norm_translation R
  differentiable := (GNS.contDiff_one R g).differentiable one_ne_zero
  tangent := GNS.fderiv_one R g

/-- The profile orbit for a boost is induced by the original Wightman
Lorentz invariance. -/
theorem boost_one (j : Fin 2) (t : ℝ) (f : RealTest) :
    boostAction R j t (GNS.one R f) = GNS.one R (boostTest j t f) :=
  boostAction_vector R j t [f]

/-- Actual small-window input. Dilation and boost generators are
identified on one tested vector at each width. No spacetime integrals,
error estimates or sharp-window limits appear in this hypothesis. -/
structure ProfileOrbit (p : Profile) (u : ℝ → Window (GNS.space R)) (Δ : ℝ) : Prop where
  source : ∀ᶠ h in 𝓝[>] (0 : ℝ), (u h).v = GNS.one R (pushScale h p.test)
  translation : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x, (u h).U x = (GNS.translation R x).restrictScalars ℝ
  scale : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    HasDerivAt (fun t => GNS.one R (scaleTest Δ t (pushScale h p.test))) (u h).r.D 0
  lorentz : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin 2, HasDerivAt
    (fun t => boostAction R j t (u h).v) ((u h).r.B j) 0

variable {R} {p : Profile} {u : ℝ → Window (GNS.space R)} {Δ : ℝ}

private theorem smear_one {v : Window (GNS.space R)}
    (hu : ∀ x, v.U x = (GNS.translation R x).restrictScalars ℝ)
    {f : Point 2 → ℝ} (hf : LocalTest f) (g : RealTest) :
    v.smear f (GNS.one R g) = ∫ x, g x • gnsTest R f x := by
  have he := GNS.smear_swap R (bundleTest f) g
  simp only [Window.smear, Window.sample, hu, gnsTest]
  simpa only [bundleTest_apply hf] using! he

/-- Both finite-motion formulas on the same already constructed
Wightman vacuum vectors. -/
theorem ProfileOrbit.covariance (h : ProfileOrbit R p u Δ) :
    OrdinaryCovariance u p.shape (gnsTest R) Δ := by
  refine ⟨fun _ _ => GNS.contDiff_one R _, ?_, ?_⟩
  · intro f hf
    filter_upwards [h.source, h.translation, h.scale, self_mem_nhdsWithin]
      with k hv hu hd (hk : 0 < k)
    refine ⟨_, ?_, hd, Eventually.of_forall fun t => ?_⟩
    · rw [scaleTest_zero, hv]
    · rw [smear_one hu hf, integral_scaleTest Δ t p hk]
  · intro f hf j
    filter_upwards [h.source, h.translation, h.lorentz, self_mem_nhdsWithin]
      with k hv hu hd (hk : 0 < k)
    refine ⟨_, ?_, hd j, Eventually.of_forall fun t => ?_⟩
    · rw [hv, boost_one, boostTest_zero]
    · rw [hv, boost_one, smear_one hu hf, integral_boostTest j t p hk]

end UniqueCFT.Diamond
end
