module

public import StressTensor.Mirror.Component
public import StressTensor.Mirror.Equivariance

/-!
# The two microscopic double-mirror characters

On the diagonal frame, exchange of the tilted coordinates is reflection
of the second lattice axis. The two odd reflections exchange the first
two axes with either both signs reversed or neither sign reversed.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Mixing
open StressTensor.Contact

inductive Frame where
  | axis
  | tilted

def Frame.first : Frame → Cube
  | .axis => Cube.axisReflection 0
  | .tilted => ⟨Equiv.swap 0 1, fun i => decide (i ≠ 2)⟩

def Frame.second : Frame → Cube
  | .axis => Cube.axisReflection 1
  | .tilted => Cube.exchange 0 1

def Frame.swap : Frame → Cube
  | .axis => Cube.exchange 0 1
  | .tilted => Cube.axisReflection 1

/-- The character is imposed on pointwise lattice readings, not merely
on an equivalence class under the critical probability measure. -/
structure Character (k : Frame) (F : SpinConfiguration → ℝ) : Prop where
  even : ∀ σ, F (fun i => !(σ i)) = F σ
  first : ∀ σ, F (σ ∘ k.first.site) = -F σ
  second : ∀ σ, F (σ ∘ k.second.site) = -F σ
  third : ∀ σ, F (σ ∘ (Cube.axisReflection 2).site) = F σ
  swap : ∀ σ, F (σ ∘ k.swap.site) = F σ

variable {S : Finset Site} {F G : SpinConfiguration → ℝ} {k : Frame}

theorem Character.smul (h : Character k F) (c : ℝ) :
    Character k (fun σ => c * F σ) where
  even σ := by rw [h.even]
  first σ := by rw [h.first, mul_neg]
  second σ := by rw [h.second, mul_neg]
  third σ := by rw [h.third]
  swap σ := by rw [h.swap]

theorem Character.sub (h : Character k F) (g : Character k G) :
    Character k (fun σ => F σ - G σ) where
  even σ := by rw [h.even, g.even]
  first σ := by rw [h.first, g.first]; abel
  second σ := by rw [h.second, g.second]; abel
  third σ := by rw [h.third, g.third]
  swap σ := by rw [h.swap, g.swap]

theorem Character.predict (h : Character k F) (ν : CriticalState) (t : ℝ)
    (hf : SpinLocal S F) :
    Character k (recordPrediction ν.val S (rim t) F) where
  even := prediction_even ν t hf h.even
  first σ := by
    simpa only [neg_one_mul] using
      prediction_cube ν k.first t hf (c := -1) (by simpa using h.first) σ
  second σ := by
    simpa only [neg_one_mul] using
      prediction_cube ν k.second t hf (c := -1) (by simpa using h.second) σ
  third σ := by
    simpa only [one_mul] using
      prediction_cube ν (Cube.axisReflection 2) t hf (c := 1) (by simpa using h.third) σ
  swap σ := by
    simpa only [one_mul] using
      prediction_cube ν k.swap t hf (c := 1) (by simpa using h.swap) σ

theorem diagonal_local : SpinLocal (box 1) diagonal := (bond_local 0).sub (bond_local 1)

theorem face_local : SpinLocal (box 1) face := average_local 0 1 (by decide)

theorem diagonal_character : Character .tilted diagonal where
  even σ := by simp only [diagonal, flip_bond]
  first σ := by simp [diagonal, site_bond, Frame.first]
  second σ := by simp [diagonal, site_bond, Frame.second, Cube.exchange]
  third σ := by simp [diagonal, site_bond, Cube.axisReflection]
  swap σ := by simp [diagonal, site_bond, Frame.swap, Cube.axisReflection]

private theorem face_third (σ : SpinConfiguration) :
    face (σ ∘ (Cube.axisReflection 2).site) = face σ := by
  let a := Cube.axisReflection 2
  have ha (x y : Site) : a.site (x + y) = a.site x + a.site y := a.act_add x y
  have hs (x y : Site) : a.site (x - y) = a.site x - a.site y := a.act_sub x y
  have h₀ : a.site (Pi.single 0 1) = Pi.single 0 1 := by
    change a.act _ = _
    rw [Cube.unit_axis]
    rfl
  have h₁ : a.site (Pi.single 1 1) = Pi.single 1 1 := by
    change a.act _ = _
    rw [Cube.unit_axis]
    rfl
  have he (x : Site) : spinValue (σ ∘ a.site) x = spinValue σ (a.site x) := rfl
  change face (σ ∘ a.site) = face σ
  simp only [face, faceAverage, faceDifference, he, ha, hs, site_zero, h₀, h₁]

theorem face_character : Character .axis face where
  even σ := by simp only [face, faceAverage, flip_face]
  first σ := site_face σ 0 1 (by decide)
  second σ := by
    unfold face
    rw [average_swap _ _ 0 1, Frame.second, site_face _ _ _ (by decide), average_swap _ _ 1 0]
  third := face_third
  swap σ := by
    rw [face, Frame.swap, face_perm _ (fun _ => rfl)]
    exact average_swap σ 0 1 0

end StressTensor.Mirror
end
