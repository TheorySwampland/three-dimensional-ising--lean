module

public import StressTensor.Route.Basic
public import StressTensor.Route.Polynomial.Main
public import Mathlib.Data.Finset.NAry

/-! A single finite alphabet for all boxes and all pairs of mirrors.
Using all four formal spin entries separately includes fixed orbits and
allows the zero values of the free-boundary extension. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Polynomial

open QFTModel.Ising3D

def spinAlphabet : Finset ℝ := {-1, 0, 1}

theorem localSpin_mem {R : ℕ} (σ : BoxConfig R) (x : Site) :
    localSpin .free σ x ∈ spinAlphabet := by
  unfold spinAlphabet localSpin
  split
  · split <;> simp
  · simp

def channelAlphabet : Finset ℝ :=
  Finset.univ.image (fun p : (Fin 4 → ↥spinAlphabet) × Color =>
    channel (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2)

theorem Y_mem (f : Fold) (R : ℕ) (x : Site) (i : Color) (σ : BoxConfig R) :
    Y f R x i σ ∈ channelAlphabet := by
  let a (w : Site) : ↥spinAlphabet := ⟨_, localSpin_mem σ w⟩
  exact Finset.mem_image.mpr ⟨(![a x, a (f.s x), a (f.t x), a (f.s (f.t x))], i),
    Finset.mem_univ _, rfl⟩

def bondAlphabet : Finset ℝ := Finset.image₂ (· * ·) channelAlphabet channelAlphabet

theorem Y_mul_Y_mem (f : Fold) (R : ℕ) (x y : Site) (i j : Color) (σ : BoxConfig R) :
    Y f R x i σ * Y f R y j σ ∈ bondAlphabet :=
  Finset.mem_image₂_of_mem (Y_mem f R x i σ) (Y_mem f R y j σ)

/-- The absorption constant is independent of the volume, mirror orbit
and chosen color. It can be fixed before choosing a transport path. -/
theorem exists_bond_poly {β : ℝ} (hb : 0 < β) :
    ∃ (d : ℝ) (n : ℕ) (p q : ℕ → ℝ), 0 < d ∧ d < 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      ∀ (f : Fold) (R : ℕ) (x y : Site) (i j : Color) (σ : BoxConfig R),
        let t := Y f R x i σ * Y f R y j σ
        Real.exp (β * t) = ∑ k ∈ Finset.range n, p k * t ^ k ∧
        Real.exp (β * t) * (1 - d * t) = ∑ k ∈ Finset.range n, q k * t ^ k := by
  obtain ⟨d, n, p, q, hd, hd', hp, hq, h⟩ := exists_poly bondAlphabet hb
  exact ⟨d, n, p, q, hd, hd', hp, hq, fun f R x y i j σ => h _ (Y_mul_Y_mem f R x y i j σ)⟩

end StressTensor.Route.Polynomial
end
