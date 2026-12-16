module

public import UniqueCFT.Lattice.Loop.ForceRadial
public import UniqueCFT.Lattice.Loop.ForceWeights
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The only radius input is the single-side identity in each
coordinate. The finite-arm estimate then constructs all saved
terms and their integrability under the physical label law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

/-- Coordinate form of the zero-length fillet variation after the
two fixed smoothings. Each shoulder is tested at its own radius. -/
def RadiusIdentity (ν : CriticalState) (P : AngularProfile) : Prop :=
  ∀ ε ∈ Ioc 0 P.η, ∀ t, ∃ f g : ℝ × ℝ → ℝ,
    RadiusDerivatives (radiusAverage P.α (angularAt P.ρ P.U ε) t) f g P.a P.b ∧
    ∀ᵐ z ∂labelSquare P.a P.b,
      f z = π/2 * freeMean ν P.α P.p ε (t+z.1) + π * wingMean P.α P.p t (opposite ν ε) z ∧
      g z = π/2 * freeMean ν P.α P.p ε (t+z.2) + π * wingMean P.α P.p t (active ν ε) z

variable {ν : CriticalState} {P : AngularProfile} {c D K A X C F : ℝ}

theorem RadiusIdentity.saved (h : RadiusIdentity ν P)
    (ha : FarArmBound ν P.α (2*P.η) c D K A)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : Reserve P.p C P.η) (hp : P.p ≤ 1/12) (hC : freeCost K c + 2 ≤ C)
    (hf : ForceControl (planeForce ν) P.η F) (hg : Shoulder.Balance (planeEntropy ν) P.η)
    (hX : ∀ u, pairReading ν P.α u ∈ Icc 0 X) :
    SavedPressure ν P C (radialError P X A) π (2 * capConstant P) := by
  intro ε he t
  have := labelSquare.probability P.bounds.width
  have hη : P.η ≤ π / 2 := by linarith only [hr.small,pi_gt_three]
  have hβ : ε ∈ Ioo 0 π := ⟨he.1,he.2.trans_lt hg.angle⟩
  have hp' := hp.trans_lt (by norm_num : (1/12:ℝ) < 1)
  obtain ⟨f,g,hreg,hread⟩ := h ε he t
  obtain ⟨hi,hj,hpair⟩ := pairWork_split ν P hf hg hη hp' he t
  let l := wingMean P.α P.p t (opposite ν ε)
  let r := wingMean P.α P.p t (active ν ε)
  let d := capConstant P * P.p * capMean ν P.α P.p ε t
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (capConstant_pos P).le hr.power.le)
    (capMean_nonneg ν P.kernel _ he.1 t)
  have hi' : Integrable (fun z => π * l z + d) (labelSquare P.a P.b) :=
    (hi.const_mul π).add (integrable_const d)
  have hj' : Integrable (fun z => π * r z + d) (labelSquare P.a P.b) :=
    (hj.const_mul π).add (integrable_const d)
  refine ⟨{ first := f
            second := g
            left := fun z => π * l z + d
            right := fun z => π * r z + d
            regular := hreg
            finite := hi'.add hj'
            nonneg := ?_
            lower := ?_ },?_⟩
  · refine .of_forall fun z => ⟨add_nonneg (mul_nonneg pi_pos.le ?_) hd,
      add_nonneg (mul_nonneg pi_pos.le ?_) hd⟩
    · exact wingMean_nonneg P.kernel hr.power hp' (opposite_positive ν hβ) _ _
    exact wingMean_nonneg P.kernel hr.power hp' (active_positive ν hβ) _ _
  · filter_upwards [hread,labelSquare.interior P.a P.b] with z hz hx
    have hl := ha.radial hc hc' hD hK hA hr hp hC hX he hx.1 t
    have hr' := ha.radial hc hc' hD hK hA hr hp hC hX he hx.2 t
    simp only [l,r,d,hz.1,hz.2]
    constructor
    · linarith only [hl]
    linarith only [hr']
  · rw [integral_add hi hj] at hpair
    change _ ≤ ∫ z, (π*l z+d) + (π*r z+d) ∂labelSquare P.a P.b
    rw [integral_add hi' hj',integral_add (hi.const_mul π) (integrable_const d),
      integral_add (hj.const_mul π) (integrable_const d)]
    simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
    linarith only [congrArg (π * ·) hpair]

end UniqueCFT.Selection.Loop
end
