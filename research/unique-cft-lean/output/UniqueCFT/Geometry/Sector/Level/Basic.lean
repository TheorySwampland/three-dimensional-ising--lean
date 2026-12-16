module

public import UniqueCFT.Geometry.Cone.Angular.Data
public import Mathlib.Topology.Semicontinuity.Basic

/-! Scalar hypotheses for bounded angular profiles. The seam limit
is needed only for constant backgrounds and the separation identity
only for changes on opposite sides of a positive gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

def bounded : Set (ℝ → ℝ) :=
  {F | Continuous F ∧ ∃ c d : ℝ, 0 < c ∧ ∀ y, F y ∈ Icc c d}

structure Band (c d : ℝ) (F : ℝ → ℝ) : Prop where
  regular : UpperSemicontinuous F
  bounds : ∀ y, F y ∈ Icc c d

structure Laws (H : (ℝ → ℝ) → ℝ) : Prop where
  mono {c d : ℝ} {F G : ℝ → ℝ} : 0 < c → Band c d F → Band c d G → F ≤ G → H G ≤ H F
  split {c d z η : ℝ} {F G : ℝ → ℝ} : 0 < c → 0 < η → Band c d F → Band c d G →
    (∀ y, z-η ≤ y → F y = c) → (∀ y, y ≤ z+η → G y = c) →
    H F + H G = H (F ⊔ G) + H (fun _ => c)
  fill {c d : ℝ} {F : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} (Z : Finset ℝ) :
    0 < c → c < d → (∀ n, Band c d (F n)) → (∀ n, 0 < ε n) →
    Tendsto ε atTop (𝓝 0) → (∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) →
    Tendsto (fun n => H (F n)) atTop (𝓝 (H (fun _ => d)))
  descend {c d : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} : 0 < c →
    (∀ n, Band c d (F n)) → Band c d G → Antitone F →
    (∀ y, Tendsto (fun n => F n y) atTop (𝓝 (G y))) →
    Tendsto (fun n => H (F n)) atTop (𝓝 (H G))

end UniqueCFT.Geometry.Sector.Level
end
