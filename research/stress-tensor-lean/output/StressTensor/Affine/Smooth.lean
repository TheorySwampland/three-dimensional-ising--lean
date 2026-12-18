module

public import StressTensor.Affine.Shrink
public import StressTensor.Affine.Locality.Velocity

/-! The same centering and priority restriction work with a scalar
gain and a general velocity. These operations only use values on the
observation domain, even though neighboring spins enter the signal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Ward (noise restrictNoise fluctuation)
open Locality (RawCrop RawFar Smooth Window)

variable {ν : CriticalState} {s : ℕ} {y : Site} {D E : Finset Site}
    {α d H N B L l : ℝ} {u v : Site → Point 2} {γ δ : Site → ℝ}

theorem direction_congr (b : Site → ℝ) (he : ∀ i ∈ D, u i = v i ∧ γ i = δ i) :
    direction D b u γ = direction D b v δ := by
  have h : rawDirection D b u γ = rawDirection D b v δ := by
    funext σ
    ext i
    simp only [rawDirection,WithLp.ofLp_toLp,change,(he _ i.property).1,(he _ i.property).2]
  rw [direction,direction,h]

theorem fluctuation_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : CriticalState) (b : Site → ℝ) (p : ↥D → ι) (i : ι)
    (he : ∀ j ∈ D, u j = v j ∧ γ j = δ j)
    (σ : SpinConfiguration) (w : Ward.Noise D) :
    fluctuation ν D b u γ p i σ w = fluctuation ν D b v δ p i σ w := by
  have hs : score ν D b u γ = score ν D b v δ := by
    rw [score,score,direction_congr b he]
  have hm : meanScore ν D b u γ = meanScore ν D b v δ := by
    funext T τ
    simp only [meanScore,hs]
  simp only [fluctuation,Ward.reveal,increment,direction_congr b he,uncentered,hm]

theorem Locality.RawCrop.noisy (hb : RawCrop ν s α d H N B)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hs : 0 < s) (h : E ⊆ D)
    (hL : Window D y L) (hl : Window E y l) (hr : (s:ℝ) ≤ l) (hu : l ≤ L)
    (hv : Smooth y s H u γ) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (fun z => fluctuation ν D (strength ν s) u γ (label D s y) (origin D s y) z.1 z.2 -
        fluctuation ν E (strength ν s) u γ (label E s y) (origin E s y)
          z.1 (restrictNoise h z.2)) (B * (l/s)^(-N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := strength_valid (D := D) ν hs hα hd
  have he := centered_sub_bound ν D (strength ν s) u γ (label D s y) (origin D s y)
    (padded E (strength ν s)) (K := B*(l/s)^(-N))
    (fun P _ => hb D E h y L l hr hu hL hl _ _ _ h₁ h₂ h₃ (add_center_far hs P) u γ hv)
  refine he.congr (.of_forall fun z => ?_)
  dsimp only
  rw [centered_pad h]
  rfl

theorem Locality.RawFar.noisy (hb : RawFar ν s α d H N B)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hs : 0 < s)
    (hL : Window D 0 L) (hr : (s:ℝ) ≤ L)
    (hy : L/2 ≤ (latticeRadius y : ℝ)) (hy' : (latticeRadius y : ℝ) ≤ 16*L)
    (hv : Smooth y s H u γ) (hzero : ∀ i, L/4 < (latticeRadius i:ℝ) → u i = 0 ∧ γ i = 0) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (fun z => fluctuation ν D (strength ν s) u γ (label D s y) (origin D s y) z.1 z.2)
      (B * (L/s)^(-N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := strength_valid (D := D) ν hs hα hd
  have he : L2Bound (spinLaw ν D)
      (contrast ν D (strength ν s) u γ (label D s y) (origin D s y)) (B*(L/s)^(-N)) := by
    apply average_bound
    intro P _
    exact hb D y L hr hL hy hy' _ _ _ h₁ h₂ h₃ (add_center_far hs P) u γ hv hzero
  exact (center_bound he).congr (.of_forall fun z => (centered_eq _ _ _ _ _ _ _ z).symm)

end StressTensor.Affine
end
