module

public import StressTensor.IsingIII.DoubleCone.Delay.Identity

/-! From an identity of ordered Euclidean point functions to its real
smeared counterpart. The same compact set and all delays are chosen
before any of the tensor components are compared. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}
open MeasureTheory
open Boundary (Amplitude Lift Varies interiorBox)
variable {F : ComplexConfig 2 n → ℂ} {A : Input n → ℂ}

variable {ι : Type*} [Fintype ι] {P : Config 2 n → ℂ}
    {W G : ι → ComplexConfig 2 n → ℂ} {Q : ι → Config 2 n → ℂ}

theorem TubeBound.source (hF : TubeBound F) : DifferentiableOn ℂ F (domain n) :=
  fun z hz => ((hF.smooth z hz.1).differentiableAt one_ne_zero).differentiableWithinAt

theorem TubeBound.image (hF : TubeBound F) :
    DifferentiableOn ℂ (F ∘ mapPoints) (domain n) := by
  intro z hz
  exact (((hF.smooth _ hz.2.2).differentiableAt one_ne_zero).comp z
    ((smooth_map hz.2.1).differentiableAt (by simp))).differentiableWithinAt

def rayIntegral (c : Fin n → ℝ) (P : Config 2 n → ℂ)
    (F : ComplexConfig 2 n → ℂ) (e : ℝ) :=
  ∫ X, P X * F (verticalPoints c e X)

/-- The limit along every strictly increasing positive imaginary-time ray. -/
def RayLimit (P : Config 2 n → ℂ) (F : ComplexConfig 2 n → ℂ) (l : ℂ) : Prop :=
  ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → StrictMono c →
    Tendsto (rayIntegral c P F) (𝓝[>] (0 : ℝ)) (𝓝 l)

private theorem image_integrable (hK : IsCompact K) (hk : K ⊆ cone)
    (hc : Safe K c b) {e : ℝ} (he : e ∈ Ioc 0 b)
    (hF : TubeBound F) (hP : ContDiff ℝ ∞ P) (hs : ∀ X ∉ cube K n, P X = 0)
    {w : ComplexConfig 2 n → ℂ} (hw : ∀ z ∈ positiveDenominator n, ContDiffAt ℂ ∞ w z) :
    Integrable (fun X => P X * w (verticalPoints c e X) * F (mapPoints (verticalPoints c e X)))
      volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := cube K n) ?_).mp
    (ContinuousOn.integrableOn_compact (compact_cube hK n) ?_)
  · intro X hx
    by_contra hh
    exact hx (by simp [hs _ hh])
  · intro X hX
    have hd := vertical_branch (X := X) (fun i => hk (hX i)) c e
    have hm : mapPoints (verticalPoints c e X) ∈ forwardTube n := by
      rw [mapPoints, ← sweep_one]
      exact (hc.sweep_margin he ⟨zero_le_one,le_rfl⟩ hX).forward he.1
    have hv : ContinuousAt (verticalPoints c e) X :=
      (smooth_vertical c).continuous.continuousAt.comp
        (f := fun Y : Config 2 n => (e,Y)) (continuous_const.prodMk continuous_id).continuousAt
    have ht := (hw _ hd).continuousAt.comp (f := verticalPoints c e) hv
    have hg := (smooth_map hd).continuousAt.comp (f := verticalPoints c e) hv
    have hf := (hF.smooth _ hm).continuousAt.comp (f := mapPoints ∘ verticalPoints c e) hg
    exact ((hP.continuous.continuousAt.mul ht).mul hf).continuousWithinAt

/-- Apply the Wick equality in the interior before taking the smeared
boundary limit. Finite sums permit a mixing of tensor components. -/
theorem transport (hF : TubeBound F) (hG : ∀ i, TubeBound (G i))
    (hW : ∀ i, ∀ z ∈ positiveDenominator n, ContDiffAt ℂ ∞ (W i) z)
    (hP : ContDiff ℝ ∞ P) (hK : IsCompact K) (hk : K ⊆ cone)
    (hs : ∀ X ∉ cube K n, P X = 0)
    (hQ : ∀ i, ∀ Y ∉ cube wedge n, Q i Y = 0)
    (hw : ∀ X ∈ patch n, F (wick ∘ X) = ∑ i, W i (wick ∘ X) * G i (mapPoints (wick ∘ X)))
    (he : ∀ i, ∀ X ∈ cube cone n,
      P X * W i (realPoint ∘ X) = (jacobian X : ℂ) * Q i (g ∘ X))
    {l : ℂ} {r : ι → ℂ} (hl : RayLimit P F l) (hr : ∀ i, RayLimit (Q i) (G i) (r i)) :
    l = ∑ i, r i := by
  obtain ⟨L,hL,hc,hKL,ht⟩ := stable_compact hK hk
  obtain ⟨c,ho⟩ := exists_ordered hL hc n
  obtain ⟨b,hb,hb'⟩ := ho.safe hL hc
  have hp (X : Config 2 n) (hx : X ∉ cube L n) : P X = 0 :=
    hs X (fun h => hx fun i => hKL (h i))
  let H := fun z => ∑ i, W i z * G i (mapPoints z)
  have hh : DifferentiableOn ℂ H (domain n) := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    refine DifferentiableOn.mul ?_ (hG i).image
    exact fun z hz => ((hW i z hz.2.1).differentiableAt (by simp)).differentiableWithinAt
  let B (i : ι) (e : ℝ) (X : Config 2 n) :=
    P X * W i (verticalPoints c e X) * G i (mapPoints (verticalPoints c e X))
  have hv (i : ι) : Tendsto (fun e => ∫ X, B i e X) (𝓝[>] 0) (𝓝 (r i)) :=
    (hG i).window_limit ho hL hc hP hp (hQ i) (hW i) (he i) (hr i c ho.pos ho.strict)
  refine tendsto_nhds_unique_of_eventuallyEq (hl c ho.pos ho.strict)
    (tendsto_finsetSum _ fun i _ => hv i) ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with e he'
  have hi (i : ι) : Integrable (B i e) volume :=
    image_integrable hL hc hb' he' (hG i) hP hp (hW i)
  rw [rayIntegral, ← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change P X * F (verticalPoints c e X) = ∑ i, B i e X
  by_cases hx : X ∈ cube L n
  · rw [hb'.continue_eq hc ht he' hx hF.source hh hw]
    simp only [H, Finset.mul_sum, B, mul_assoc]
  · simp [hp X hx, B]

#check @TubeBound.source
#print axioms TubeBound.source
#check @TubeBound.image
#print axioms TubeBound.image
#check @RayLimit
#print axioms RayLimit
#check @transport
#print axioms transport

end StressTensor.IsingIII.DoubleCone.Delay
end
