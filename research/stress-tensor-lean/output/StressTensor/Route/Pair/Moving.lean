module

public import StressTensor.Route.Pair.Projection
public import StressTensor.Route.Character
public import StressTensor.Primary.Frame

/-! The angular tests use axis directions for the tilted mirrors and
the two diagonals of the coordinate face for the axis mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open Joint
open Primary.Frame (plus minus plus_radius minus_radius)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {o u v l q : ℕ → Site} {h : ℕ → ℕ}
    {x y e f : Point 2} {r ρ t : ℝ}

namespace Pair

theorem difference_limit (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hm : MagneticFamily ν p μ z D.magnetic) (hr : 0 < r)
    (he : radius e = 1) (hf : radius f = 1) (hρ : 4*r ≤ ρ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 (x + r • e)))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 (x - r • e)))
    (hl : Tendsto (fun j => latticePoint (a j) (l j)) atTop (𝓝 (x + r • f)))
    (hq : Tendsto (fun j => latticePoint (a j) (q j)) atTop (𝓝 (x - r • f)))
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ} (hF : ∀ j, SpinLocal (S j) (F j))
    (hval : ∀ᶠ j in atTop, ∀ σ, F j σ =
      spinValue σ (u j) * spinValue σ (v j) - spinValue σ (l j) * spinValue σ (q j)) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 •
        Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν (hF j)))) atTop
      (𝓝 (bulkMap μ (D.pairForecast x e r ρ - D.pairForecast x f r ρ))) := by
  rw [map_sub]
  refine ((pair_limit w hc hm hr he hρ ho hu hv).sub
    (pair_limit w hc hm hr hf hρ ho hl hq)).congr' ?_
  filter_upwards [hval] with j hj
  rw [← map_sub, ← map_smul]
  apply congrArg (Kernel.forecast w o ρ j)
  apply Lp.ext
  filter_upwards [joined_ae w z u v j, joined_ae w z l q j,
    Lp.coeFn_sub (joined w z u v j) (joined w z l q j),
    Lp.coeFn_smul ((z (a j) : ℝ)^2) (Kernel.lift w j (Mirror.reading ν (hF j))),
    Kernel.lift_ae w j (Mirror.reading_ae ν (hF j))] with ω h₁ h₂ h₃ h₄ h₅
  simp only [h₃, h₄, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₁, h₂, h₅, hj, magnetic]
  ring

theorem point_add (a : ℝ) (u v : Site) :
    latticePoint a (u + v) = latticePoint a u + latticePoint a v := by
  ext d
  simp [latticePoint, mul_add]

theorem point_sub (a : ℝ) (u v : Site) :
    latticePoint a (u - v) = latticePoint a u - latticePoint a v := by
  ext d
  simp [latticePoint, mul_sub]

theorem add_sites (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 y)) :
    Tendsto (fun j => latticePoint (a j) (u j + v j)) atTop (𝓝 (x + y)) :=
  (hu.add hv).congr fun _ => (point_add _ _ _).symm

theorem sub_sites (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 y)) :
    Tendsto (fun j => latticePoint (a j) (u j - v j)) atTop (𝓝 (x - y)) :=
  (hu.sub hv).congr fun _ => (point_sub _ _ _).symm

theorem along_axis (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t)) (i : Fin 3) :
    Tendsto (fun j => latticePoint (a j) (Pi.single i (h j : ℤ))) atTop
      (𝓝 (t • UniqueCFT.Radial.axis i)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  by_cases hd : d = i
  · simpa [UniqueCFT.Radial.axis, latticePoint, hd] using hh
  simp [UniqueCFT.Radial.axis, latticePoint, hd]

theorem length_pos (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t)) (ht : 0 < t) :
    ∀ᶠ j in atTop, h j ≠ 0 := by
  filter_upwards [hh.eventually_const_lt ht] with j hj
  intro hn
  simp [hn] at hj

theorem plus_length (t : ℝ) : (Real.sqrt 2 * t) • plus =
    t • UniqueCFT.Radial.axis 0 + t • UniqueCFT.Radial.axis 1 := by
  rw [Primary.Frame.plus, smul_smul,
    show Real.sqrt 2 * t * (Real.sqrt 2 / 2) = t by
      linear_combination (t/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), smul_add]

theorem minus_length (t : ℝ) : (Real.sqrt 2 * t) • minus =
    t • UniqueCFT.Radial.axis 0 - t • UniqueCFT.Radial.axis 1 := by
  rw [Primary.Frame.minus, smul_smul,
    show Real.sqrt 2 * t * (Real.sqrt 2 / 2) = t by
      linear_combination (t/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), smul_sub]

end Pair

theorem tendsto_J (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hv : MagneticFamily ν p μ z D.magnetic)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t))
    (ht : 0 < t) (hρ : 4*t ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ)^2 •
        Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν (J_local (h j) (o j))))) atTop
      (𝓝 (bulkMap μ (D.pairForecast x (UniqueCFT.Radial.axis 0) t ρ -
        D.pairForecast x (UniqueCFT.Radial.axis 1) t ρ))) := by
  have h₀ := Pair.along_axis hh 0
  have h₁ := Pair.along_axis hh 1
  refine Pair.difference_limit w hc hv ht (UniqueCFT.Radial.radius_axis 0)
    (UniqueCFT.Radial.radius_axis 1) hρ ho (Pair.add_sites ho h₀) (Pair.sub_sites ho h₀)
    (Pair.add_sites ho h₁) (Pair.sub_sites ho h₁) (fun j => J_local (h j) (o j)) ?_
  filter_upwards [Pair.length_pos hh ht] with j hj σ
  rw [J, ite_eq_right hj]

theorem tendsto_Jface (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hv : MagneticFamily ν p μ z D.magnetic)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t))
    (ht : 0 < t) (hρ : 4*(Real.sqrt 2*t) ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ)^2 •
        Kernel.forecast w o ρ j (Kernel.lift w j (Mirror.reading ν (Jface_local (h j) (o j))))) atTop
      (𝓝 (bulkMap μ (D.pairForecast x plus (Real.sqrt 2*t) ρ -
        D.pairForecast x minus (Real.sqrt 2*t) ρ))) := by
  have h₀ := Pair.along_axis hh 0
  have h₁ := Pair.along_axis hh 1
  refine Pair.difference_limit w hc hv (by positivity) plus_radius minus_radius hρ ho
    (u := fun j => o j + Pi.single 0 (h j : ℤ) + Pi.single 1 (h j : ℤ))
    (v := fun j => o j - Pi.single 0 (h j : ℤ) - Pi.single 1 (h j : ℤ))
    (l := fun j => o j + Pi.single 0 (h j : ℤ) - Pi.single 1 (h j : ℤ))
    (q := fun j => o j - Pi.single 0 (h j : ℤ) + Pi.single 1 (h j : ℤ))
    ?_ ?_ ?_ ?_ (fun j => Jface_local (h j) (o j)) ?_
  · rw [Pair.plus_length, ← add_assoc]
    exact Pair.add_sites (Pair.add_sites ho h₀) h₁
  · rw [Pair.plus_length, ← sub_sub]
    exact Pair.sub_sites (Pair.sub_sites ho h₀) h₁
  · rw [Pair.minus_length, ← add_sub_assoc]
    exact Pair.sub_sites (Pair.add_sites ho h₀) h₁
  · rw [Pair.minus_length, sub_sub_eq_add_sub, add_sub_right_comm]
    exact Pair.add_sites (Pair.sub_sites ho h₀) h₁
  · filter_upwards [Pair.length_pos hh ht] with j hj σ
    simp only [Jface, ite_eq_right hj]

end StressTensor.Route
end
