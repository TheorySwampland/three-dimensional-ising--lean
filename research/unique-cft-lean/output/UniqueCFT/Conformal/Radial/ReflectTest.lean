module

public import UniqueCFT.Conformal.Radial.Chart

/-! Intertwining of Euclidean time reflection and spherical inversion
on smooth measurements. A single plane cut removes both singular
positions from the test. The identity includes the test Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Chart

open Coupling GNS.Spectrum.Wick QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def Away (f : RealTest) := HasCompactSupport ⇑f ∧ ∀ x ∈ tsupport ⇑f, x 0 ≠ 0

variable {f : RealTest} (Δ : ℝ)

theorem Away.good (h : Away f) : Kelvin.Good f :=
  ⟨h.1,fun hz => h.2 _ hz rfl⟩

theorem Away.moved (h : Away f) : Kelvin.Good (last.pull f) := by
  refine ⟨last.pull_compact h.1,?_⟩
  rw [show ⇑(last.pull f) = ⇑f ∘ ⇑last.motion from funext (last.pull_apply f),
    tsupport_comp_eq_preimage]
  intro he
  exact h.2 _ he (by rw [last_apply]; rfl)

theorem Away.inverted (h : Away f) : Away (Kelvin.test Δ f h.good) := by
  refine ⟨(Kelvin.test_good Δ f h.good).1,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := Kelvin.test_support Δ f h.good hx
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (radius_pos_of_ne _ (h.good.nonzero hy)).ne')) (h.2 y hy)

def chartTest (f : RealTest) (h : Away f) : RealTest :=
  first.pull (Kelvin.test Δ (last.pull f) h.moved)

theorem chartTest_apply (h : Away f) (x : Point 2) :
    chartTest Δ f h x = radius (first.motion x) ^ (2*Δ-6) * f (point x) := by
  rw [chartTest,Rigid.pull_apply,Kelvin.test_apply,Rigid.pull_apply]
  rfl

private theorem vanishes (h : Away f) {x : Point 2} (hx : x 0 = 0) : f x = 0 :=
  not_not.mp fun hn => h.2 x (subset_tsupport _ hn) hx

theorem chartTest_reflect (h : Away f) :
    chartTest Δ (Kelvin.test Δ f h.good) (h.inverted Δ) =
      timeMirror.pull (chartTest Δ f h) := by
  ext x
  rw [chartTest_apply,Kelvin.test_apply,Rigid.pull_apply,chartTest_apply]
  by_cases hx : x 1 = 0
  · have hl : Kelvin.inv (point x) 0 = 0 := by
      rw [Kelvin.inv,Pi.smul_apply,point_apply]
      simp [hx]
    have hr : point (timeMirror.motion x) 0 = 0 := by
      rw [point_apply,mirror_apply]
      simp [hx]
    rw [vanishes h hl,vanishes h hr,mul_zero,mul_zero,mul_zero]
  rw [reflect_point hx,radius_product hx,Real.mul_rpow
    (show 0 ≤ radius (first.motion x) from Real.sqrt_nonneg _)
    (show 0 ≤ radius (point x) from Real.sqrt_nonneg _),mul_assoc]

end UniqueCFT.Radial.Chart
end
