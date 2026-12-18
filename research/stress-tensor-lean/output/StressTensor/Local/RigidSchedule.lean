module

public import StressTensor.Local.Grid.Rigid.Identity
public import StressTensor.Local.Parallel
public import StressTensor.Local.Cosine

/-! A rigid frame, observed on an independent physical grid. Both
magnetic sensors and model densities are compared to the same frozen
reference. Null sets on boundaries are immaterial. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RigidSchedule

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation
open StressTensor.Affine.Rotated (coord)
open Grid (Box siteLift Physical StableAlong grid)
open Grid.Rigid (turn)
open scoped Topology RealInnerProductSpace

variable {U : Tensor} (s : ℕ → ℕ) (L K : ℕ) (hU : U.transpose * U = 1)

abbrev rotated (n : ℕ) := (turn hU 0).comp (siteLift (s n) K)
abbrev Common (m n : ℕ) := commonSpace (siteLift (s m) L) (rotated s K hU n)
abbrev left (m n : ℕ) := leftSensor (siteLift (s m) L) (rotated s K hU n)
abbrev right (m n : ℕ) := rightSensor (siteLift (s m) L) (rotated s K hU n)
abbrev first (m n : ℕ) (y : Common s L K hU m n) := readProjection (left s L K hU m n) y
abbrev last (m n : ℕ) (y : Common s L K hU m n) := readProjection (right s L K hU m n) y
abbrev reference (m n : ℕ) := stdGaussian (Common s L K hU m n)

theorem first_law (m n : ℕ) :
    MeasurePreserving (first s L K hU m n) (reference s L K hU m n) (Schedule.pure s L m) :=
  measurePreserving_readProjection (left s L K hU m n)

theorem last_law (m n : ℕ) :
    MeasurePreserving (last s L K hU m n) (reference s L K hU m n) (Schedule.pure s K n) :=
  measurePreserving_readProjection (right s L K hU m n)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {s L K} {I J : ℕ → Finset Site} {A : Set (Point 2)}

theorem matching (hm : StableAlong s I A)
    (he : ∀ᵐ x ∂volume, ∀ᶠ n in atTop,
      (grid (s n)).site x ∈ I n ↔ (grid (s n)).site (coord U 0 x) ∈ J n)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Grid.Rigid.Matching 1 U 0 0 (s ∘ a) (s ∘ b) (I ∘ a) (J ∘ b) := by
  filter_upwards [hm,he] with x hx hx'
  filter_upwards [ha.eventually hx,hb.eventually hx,hb.eventually hx'] with n h₁ h₂ h₃
  rw [Grid.Rigid.unit]
  exact (h₁.trans h₂.symm).trans h₃

theorem density (h : IsMagneticCFTLimit ν z μ W Δ)
    (hs : Tendsto s atTop atTop) (hI : ∀ n, I n ⊆ Box (s n) L) (hJ : ∀ n, J n ⊆ Box (s n) K)
    (hm : StableAlong s I A)
    (he : ∀ᵐ x ∂volume, ∀ᶠ n in atTop,
      (grid (s n)).site x ∈ I n ↔ (grid (s n)).site (coord U 0 x) ∈ J n) :
    CrossDensity (reference s L K hU) (first s L K hU) (last s L K hU)
      (Schedule.masked s L ν I) (Schedule.masked s K ν J) := by
  apply CrossDensity.of_pair
  intro a b ha hb
  have h1 : (1:Tensor).transpose * 1 = 1 := by simp
  have hh := Grid.Rigid.lim_rotated h h1 hU (hs.comp ha) (hs.comp hb)
    (fun n => hI (a n)) (fun n => hJ (b n)) (matching hm he ha hb)
    (fun n => left s L K hU (a n) (b n)) (fun n => right s L K hU (a n) (b n))
    (fun n x y => by rw [Grid.Rigid.turn_identity]; rfl)
  simp only [Schedule.masked,first,last,Mixture.density_readProjection]
  exact hh

variable {v : ∀ n, Schedule.Space s L n} {v' : ∀ n, Schedule.Space s K n} {w : Physical}

theorem cosine
    (hv : Tendsto (fun n => siteLift (s n) L (v n)) atTop (𝓝 w))
    (hv' : Tendsto (fun n => turn hU 0 (siteLift (s n) K (v' n))) atTop (𝓝 w)) :
    CrossFourth (reference s L K hU) (first s L K hU) (last s L K hU)
      (fun n => Remote.cosine (v n)) (fun n => Remote.cosine (v' n)) := by
  let B := ‖w‖ + 1
  have hB : ‖w‖ < B := lt_add_one _
  have hu : ∀ᶠ n in atTop, ‖v n‖ ≤ B := by
    simpa only [LinearIsometry.norm_map] using hv.norm.eventually_le_const hB
  have hu' : ∀ᶠ n in atTop, ‖v' n‖ ≤ B := by
    simpa only [LinearIsometry.norm_map] using hv'.norm.eventually_le_const hB
  apply CrossFourth.of_pair (first_law s L K hU) (last_law s L K hU)
  · exact Eventually.of_forall fun n => by
      simpa only [add_zero] using Remote.cosine_moments (v n) 0 4 (by simp)
  · exact Eventually.of_forall fun n => by
      simpa only [add_zero] using Remote.cosine_moments (v' n) 0 4 (by simp)
  intro a b ha hb
  have hh : Tendsto (fun n => ‖right s L K hU (a n) (b n) (v' (b n)) -
      left s L K hU (a n) (b n) (v (a n))‖) atTop (𝓝 0) := by
    have ht := (hv'.comp hb).dist (hv.comp ha)
    rw [dist_self] at ht
    refine ht.congr fun n => ?_
    rw [← dist_eq_norm]
    rfl
  simp only [first,last,Schedule.cosine_projection]
  apply Remote.tendsto_cosine_fourth (B := B) hh
  · simpa only [LinearIsometry.norm_map] using hb.eventually hu'
  simpa only [LinearIsometry.norm_map] using ha.eventually hu

end StressTensor.Local.RigidSchedule
end
