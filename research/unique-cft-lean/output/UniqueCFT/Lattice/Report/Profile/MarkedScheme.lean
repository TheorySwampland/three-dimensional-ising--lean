module

public import UniqueCFT.Lattice.Report.Profile.Marked
public import UniqueCFT.Lattice.Report.Null.StationaryLaw

/-! Joint differentiability of the stationary marked kernel at every
separated configuration follows from the many-point scheme. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Null.Resampling Rigidity.Profile Radial
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open scoped TensorProduct Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {E A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    [AddCommGroup E] [Module ℝ E] [Module A E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]
    {b : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {n : ℕ} {T : Reading b n Y} {φ ψ : Y → Y}
    {ℓ : Local A Y →ₗ[A] A} {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E}

local instance (priority := low) inputGroup : NormedAddCommGroup E := inducedGroup E
local instance (priority := low) inputSpace : NormedSpace ℝ E := inducedSpace E
local instance (priority := low) outputGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) outputSpace : NormedSpace ℝ A := inducedSpace A

theorem marked_scheme (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q)
    (ho : Odd n) (hn : 2 ≤ n)
    (hℓ : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ ℓ)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local A Y,
      Far.FiniteOrder d p (fun k => project b w a q k (((shiftA A Y i - 1)^N) X)))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (C v) ∈ extended b w a q) :
    Scheme (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n (separation ι)
      (manyCoupling (fun _ => (C.restrictScalars ℝ).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z) := by
  refine many_scheme (H := ℝ) (L := meanToMark ℓ) (D := markOutput A)
    h hq ho hn (MeanContinuous.scalar (ℓ := ℓ) hℓ.continuous) ?_ hs ?_ (fun _ y => hJ y)
  · intro X hX
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill X hX,map_zero]
  intro X
  rw [markOutput_apply,markOutput_apply,hℓ.invariant]
  rfl

omit [Fintype Y] in
theorem marked_joint_of_scheme
    (hs : Scheme (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n (separation ι)
      (manyCoupling (fun _ => (C.restrictScalars ℝ).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z))
    (x : Config ι) (hx : x ∈ (separation ι).region) :
    Rigidity.Ward.Joint (markedKernel ι ℓ J C n) x := by
  let _ := inducedComplete A
  exact joint_of_differentiable ((hs.smooth.differentiableOn (by simp) x hx).differentiableAt
    ((separation ι).region_open.mem_nhds hx))

end UniqueCFT.Report.Profile
end
