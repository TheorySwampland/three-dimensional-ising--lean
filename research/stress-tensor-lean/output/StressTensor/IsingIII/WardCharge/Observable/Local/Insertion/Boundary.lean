module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Shift
public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Charge
public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Smooth

/-! Smearing the spatial slices in real time recovers the two orders
of the translated current. This takes the boundary at fixed exterior
tube coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)
open Complex (I)
open scoped ContDiff

variable {τ : JointField.TensorLabel 2 Λ} {l : Fin n → Λ} {i : Fin n}
    {h : Time} {η : Space} {z : Position n}

theorem speed_smooth (c : Fin 10 → ℂ) (p : Fin 3 → ℂ) (j : Fin 3) :
    ContDiff ℝ ∞ (speed c p j) := by
  apply ContDiff.sum
  exact fun k _ => contDiff_const.mul
    ((Polynomial.basis_smooth k j).comp (contDiff_const.add contDiff_id))

theorem speed_differentiable (c : Fin 10 → ℂ) (p : Fin 3 → ℂ) (j : Fin 3) :
    Differentiable ℂ (speed c p j) := by
  apply Differentiable.fun_sum
  exact fun k _ => differentiable_const _ |>.mul
    ((Polynomial.basis_differentiable k j).comp (differentiable_const _ |>.add differentiable_id))

variable (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ) (i : Fin n)
    (c : Fin 10 → ℂ) (p : Fin 3 → ℂ)

def component (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (η : Space) (c : Fin 10 → ℂ)
    (p : Fin 3 → ℂ) (z : Position n) (j : Fin 3) (q : ℂ) : ℂ :=
  ∫ y : Place, (η y : ℂ) * speed c p j ![q,(y 0:ℂ),(y 1:ℂ)] *
    Bridge.kernel W l (τ 0 j) i z q y

/-- The complex time face, with the current inserted to the left or
right of the marked point according to the sign of the height. -/
def face (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (η : Space) (c : Fin 10 → ℂ)
    (p : Fin 3 → ℂ) (z : Position n) (q : ℂ) : ℂ :=
  ∑ j, component W τ l i η c p z j q

private def approachTime (b : Bool) (ε t : ℝ) : ℂ :=
  (t : ℂ) + (side b : ℂ) * ε * I

private theorem time_integrable (W : JointDistribution 2 Λ)
    (hz : z ∈ forwardTube 2 n) (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η)
    (b : Bool) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, Integrable (fun t : ℝ => h t •
      component W τ l i η c p z j (approachTime b ε t)) := by
  refine eventually_all.mpr fun j => ?_
  exact (Bridge.window_integrable W l (τ 0 j) i b hz hh hη (speed_smooth c p j)).mono
    (fun _ he => he.2)

private theorem order_limit (hs : JointSpectralSupport W)
    (hz : z ∈ forwardTube 2 n) (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η)
    (b : Bool) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, h t • face W τ l i η c p z (approachTime b ε t))
      (𝓝[>] 0) (𝓝 (∑ j, orderedReading W τ l i h η c p b z j)) := by
  have hm (j : Fin 3) : Tendsto (fun ε : ℝ => ∫ t : ℝ, h t •
      component W τ l i η c p z j (approachTime b ε t)) (𝓝[>] 0)
      (𝓝 (orderedReading W τ l i h η c p b z j)) :=
    Bridge.window_limit hs l (τ 0 j) i b hz hh hη (speed_smooth c p j)
      (weightedWindow_apply h η c p j)
  refine (tendsto_finsetSum Finset.univ fun j _ => hm j).congr' ?_
  filter_upwards [time_integrable τ l i c p W hz hh hη b] with ε hε
  simp only [face,Finset.smul_sum]
  exact (integral_finsetSum _ fun j _ => hε j).symm

/-- The jump is the linear combination of the real-time commutators.
No differentiation at the boundary is performed. -/
theorem face_limit (hs : JointSpectralSupport W) (hz : z ∈ forwardTube 2 n)
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) :
    Tendsto (Side.crossing (face W τ l i η c p z) h) (𝓝[>] 0)
      (𝓝 (∑ k, c k * scalar W τ l i h η k z p)) := by
  rw [scalar_sum]
  have hi (b : Bool) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Integrable (fun t : ℝ => h t • face W τ l i η c p z (approachTime b ε t)) := by
    filter_upwards [time_integrable τ l i c p W hz hh hη b] with ε hε
    simp only [face,Finset.smul_sum]
    exact integrable_finsetSum _ fun j _ => hε j
  have hm := order_limit τ l i c p hs hz hh hη
  refine (((hm false).sub (hm true)).const_mul I).congr' ?_
  filter_upwards [hi false,hi true] with ε h₁ h₂
  rw [← integral_sub h₁ h₂]
  simp [Side.crossing,approachTime,side,sub_eq_add_neg,smul_add]

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
