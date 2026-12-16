module

public import UniqueCFT.Lattice.Strip.Window.Transfer
public import UniqueCFT.Entropy.Contact.Covariance
import Mathlib.Tactic.Linarith

/-! Identifying the continuum rectangle values.

Vacuum-preserving unitary conjugation leaves each variational value
unchanged, including the product-state square on the algebraic tensor
product. Euclidean covariance of the local net then removes the position
and orientation from the two-window information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep PulseWord.Algebra Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- The canonical pair of bands, with no extra translation or rotation. -/
def reading (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D L g : ℝ) : ℝ :=
  mutualInfo Ω (M (band (-D) 0 L)) (M (band g (g + D) L))

/-- Only rigid motions of bounded open regions enter the comparison. -/
abbrev Rigid (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) := PlanarRigid Ω M

private theorem open_band (a b c : ℝ) : IsOpen (band a b c) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))

theorem Rigid.values (h : Rigid Ω M) (hΩ : ‖Ω‖ = 1) : Values Ω M (reading Ω M) := by
  intro p a
  let v : ℂ := ⟨p.x, p.y⟩
  let f := fun z => rotation a z - v
  obtain ⟨u, hu, hm⟩ := h a v
  have ha : p.left a = f ⁻¹' band (-p.depth) 0 p.length := by
    ext z
    simp only [Panels.left, Panels.first, Set.mem_preimage, Set.mem_ofPred_eq, mem_band,
      f, Complex.sub_re, Complex.sub_im, v, one_mul]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hb : p.right a = f ⁻¹' band p.gap (p.gap + p.depth) p.length := by
    ext z
    simp only [Panels.right, Panels.second, Set.mem_preimage, Set.mem_ofPred_eq, mem_band,
      f, Complex.sub_re, Complex.sub_im, v, one_mul]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [ha, hb, hm _ (open_band _ _ _) (window_band _ _ _).bounded,
    hm _ (open_band _ _ _) (window_band _ _ _).bounded, reading]
  simpa only [hu] using mutualInfo_conjugate u hΩ (M (band (-p.depth) 0 p.length))
    (M (band p.gap (p.gap + p.depth) p.length))

end UniqueCFT.StripWindow
end
