module

public import StressTensor.IsingIII.DoubleCone.Chart
public import StressTensor.IsingIII.DoubleCone.Window.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The two-sided scalar change of compact windows, including the
Jacobian in the magnetic test weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open scoped Topology ContDiff

namespace Window

abbrev Test (O : Set (Point 2)) := {f : RealTest // Local O f}

variable {O P : Set (Point 2)} {G J : Point 2 → Point 2} {a b : Point 2 → ℝ}

/-- The weight is specified in the source coordinates. -/
def weighted (t : Transport O P G J) (ha : ContDiffOn ℝ ∞ a O) (f : Test O) : Test P :=
  ⟨t.push (ha.comp t.smoothInv t.invMaps) f.property,
    t.push_local (ha.comp t.smoothInv t.invMaps) f.property⟩

theorem weighted_image (t : Transport O P G J) (ha : ContDiffOn ℝ ∞ a O) (f : Test O)
    {x : Point 2} (hx : x ∈ O) : (weighted t ha f).val (G x) = a x * f.val x := by
  rw [weighted, t.push_image _ _ hx, Function.comp_apply, t.left hx]

theorem weighted_inv (t : Transport O P G J) (u : Transport P O J G)
    (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b P)
    (he : ∀ x ∈ O, b (G x) * a x = 1) (f : Test O) :
    weighted u hb (weighted t ha f) = f := by
  apply Subtype.ext
  apply Local.ext (weighted u hb (weighted t ha f)).property f.property
  intro x hx
  have ht := weighted_image u hb (weighted t ha f) (t.maps hx)
  rw [t.left hx, weighted_image t ha f hx, ← mul_assoc, he x hx, one_mul] at ht
  exact ht

def equiv (t : Transport O P G J) (u : Transport P O J G)
    (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b P)
    (he : ∀ x ∈ O, b (G x) * a x = 1) (hf : ∀ y ∈ P, a (J y) * b y = 1) :
    Test O ≃ Test P :=
  ⟨weighted t ha, weighted u hb, weighted_inv t u ha hb he, weighted_inv u t hb ha hf⟩

end Window

theorem smooth_power (p : ℝ) : ContDiffOn ℝ ∞ (fun x => scale x ^ p) cone :=
  fun _ hx => ((contDiffAt_scale (d_pos hx)).rpow_const_of_ne (p := p)
    (scale_pos hx).ne').contDiffWithinAt

theorem smooth_invPower (p : ℝ) : ContDiffOn ℝ ∞ (fun y => invScale y ^ p) wedge :=
  fun _ hy => ((contDiffAt_invScale (dInv_pos hy)).rpow_const_of_ne (p := p)
    (invScale_pos hy).ne').contDiffWithinAt

/-- The magnetic scaling dimension contributes Δ and the volume change
contributes −3. The equivalence acts on compact real Schwartz tests. -/
def scalarEquiv (Δ : ℝ) : Window.Test cone ≃ Window.Test wedge :=
  Window.equiv forward backward (smooth_power (Δ - 3)) (smooth_invPower (Δ - 3))
    (fun x hx => by
      rw [← Real.mul_rpow (invScale_pos (g_mem hx)).le (scale_pos hx).le, invScale_g hx,
        Real.one_rpow])
    (fun y hy => by
      rw [← Real.mul_rpow (scale_pos (gInv_mem hy)).le (invScale_pos hy).le, scale_gInv hy,
        Real.one_rpow])

theorem scalarEquiv_apply (Δ : ℝ) (f : Window.Test cone) {x : Point 2} (hx : x ∈ cone) :
    (scalarEquiv Δ f).val (g x) = scale x ^ (Δ - 3) * f.val x :=
  Window.weighted_image forward (smooth_power (Δ - 3)) f hx

theorem scalarEquiv_symm_apply (Δ : ℝ) (f : Window.Test wedge) {y : Point 2} (hy : y ∈ wedge) :
    ((scalarEquiv Δ).symm f).val (gInv y) = invScale y ^ (Δ - 3) * f.val y :=
  Window.weighted_image backward (smooth_invPower (Δ - 3)) f hy

end StressTensor.IsingIII.DoubleCone
end
