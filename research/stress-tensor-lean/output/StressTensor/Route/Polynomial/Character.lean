module

public import StressTensor.Route.Polynomial.Infinite
public import StressTensor.Route.Polynomial.Reading
public import StressTensor.Route.Geometry.Site
import Mathlib.Tactic.Ring

/-! The four simultaneous mirror products are Walsh transforms of
the four squared channels. The signed double-odd convention disappears
after squaring. This identity includes degenerate orbits on the mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D StressTensor.Orbit StressTensor.Separation

/-- Row a, column i of the character table, in the chosen channel order. -/
def signRow (a : Fin 4) : Color → ℝ :=
  ![![1,1,1,1], ![1,-1,1,-1], ![1,1,-1,-1], ![1,-1,-1,1]] a

private theorem walsh (s : Fin 4 → ℝ) (a : Fin 4) :
    (∑ g : Fin 4, s g * s (op g a)) =
      4 * ∑ i : Color, signRow a i * (channel (s 0) (s 1) (s 2) (s 3) i) ^ 2 := by
  have ho : ∀ i j, op i j =
      ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] i j := by decide
  fin_cases a <;> norm_num [Color, Fin.sum_univ_succ, ho, signRow, channel] <;> ring

/-- Exact same-site identity for the four-color orbit reading. -/
theorem orbitReading_eq (a : Fin 4) (x : Site) (σ : SpinConfiguration) :
    orbitReading a x σ = 4 * ∑ i : Color, signRow a i * (Yinf coordinate x i σ) ^ 2 := by
  have h₀ : orbitSite 0 x = x := by ext i; fin_cases i <;> simp [orbitSite]
  have h₁ : orbitSite 1 x = coordinate.s x := by
    ext i; fin_cases i <;> simp [orbitSite, coordinate, coordinateS]
  have h₂ : orbitSite 2 x = coordinate.t x := by
    ext i; fin_cases i <;> simp [orbitSite, coordinate, coordinateT]
  have h₃ : orbitSite 3 x = coordinate.s (coordinate.t x) := by
    ext i; fin_cases i <;> simp [orbitSite, coordinate, coordinateS, coordinateT]
  simpa only [orbitReading, Yinf, h₀, h₁, h₂, h₃] using
    walsh (fun g => spinValue σ (orbitSite g x)) a

theorem orbitReading_squares (a : Fin 4) {x : Site} (hx : coordinate.accept x) :
    ReadsSquares coordinate (orbitReading a x) := by
  have he : orbitReading a x = fun σ =>
      4 * ∑ i : Color, signRow a i * (Yinf coordinate x i σ) ^ 2 := funext (orbitReading_eq a x)
  rw [he]
  exact (ReadsSquares.sum Finset.univ
    (A := fun i σ => signRow a i * (Yinf coordinate x i σ) ^ 2)
    (fun i _ => (ReadsSquares.atom hx i).smul _)).smul _

end StressTensor.Route
end
