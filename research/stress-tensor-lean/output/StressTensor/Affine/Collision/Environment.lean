module

public import StressTensor.Affine.Collision.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conversion of the uniform exterior estimates into the prediction
interface of the collision integral. An unobserved box can cross the
edge of the finite signal domain. The prior is an exact marginal of
the infinite state. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap Entropy
open Observation.Mixture (posterior)
open Observation.Gaussian (kernel)

variable {D : Finset Site} {ν : CriticalState} {o : Site} {s r : ℕ}
    {b : Site → ℝ} {l M : ℝ} {Y X : Type*} [MeasurableSpace Y]
    {U : Y → Space D} {w : Y → State D → ℝ}

def weights (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (s : ℕ) (l : ℝ) (o : Site) (U : Y → Space D) (w : Y → State D → ℝ) (a : Y) :
    State D → ℝ :=
  fun ω => Norm.outerPrior ν D b (Norm.patch D s l o) (U a) ω * w a ω

def read (D : Finset Site) (ω : State D) : SpinConfiguration :=
  extendSpin (stencil D) ω

theorem read_mem (ω : State D) {i : Site} (hi : i ∈ stencil D) :
    read D ω i = ω ⟨i, hi⟩ := by simp [read, extendSpin, hi]

theorem read_tag {x i : Site} {ω τ : State D} (he : tag D x r ω = tag D x r τ)
    (hi : r ≤ latticeRadius (i - x)) : read D ω i = read D τ i := by
  by_cases h : i ∈ stencil D
  · rw [read_mem _ h, read_mem _ h]
    exact tag_eq he _ hi
  simp [read, extendSpin, h]

private def outer (D : Finset Site) (b : Site → ℝ) (s : ℕ) (l : ℝ) (o : Site)
    (ω : State D) : Space D :=
  select (Norm.patch D s l o) 0 (signal D b ω)

omit [MeasurableSpace Y] in
private theorem weights_eq (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (s : ℕ) (l : ℝ) (o : Site) (U : Y → Space D) (w : Y → State D → ℝ) (a : Y)
    (ω : State D) :
    weights ν D b s l o U w a ω =
      prior ν D ω * (kernel (outer D b s l o ω) (U a) /
        Observation.Mixture.density (prior ν D) (outer D b s l o) (U a) * w a ω) := by
  unfold weights Norm.outerPrior posterior outer
  ring

private theorem outside_center {x i : Site} (hc : (latticeRadius (x - o) : ℝ) + r ≤ l * s)
    (hi : l * s ≤ (latticeRadius (i - o) : ℝ)) : r ≤ latticeRadius (i - x) := by
  have ht := radius_real_triangle i x o
  exact_mod_cast (show (r : ℝ) ≤ latticeRadius (i - x) by linarith)

private theorem outer_eq {x : Site} {ω τ : State D}
    (hc : (latticeRadius (x - o) : ℝ) + r ≤ l * s) (he : tag D x r ω = tag D x r τ) :
    outer D b s l o ω = outer D b s l o τ := by
  ext i
  rw [outer, outer, select_apply, select_apply]
  split
  · rfl
  next h =>
    have hi : l * s ≤ (latticeRadius (i.val - o) : ℝ) :=
      le_of_not_ge (by simpa only [Norm.patch, Finset.mem_filter, Finset.mem_univ, true_and] using h)
    change b i.val * spinValue (read D ω) i.val = b i.val * spinValue (read D τ) i.val
    simp only [spinValue, read_tag he (outside_center hc hi)]

/-- A dimensionless magnetic signal on a continuously spread lattice
label. The weight of its entire cell is the square of its coefficient
in magnetic units. -/
def field (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site) (ω : State D)
    (z : X) : ℝ := unit ν s * spinValue (read D ω) (p z)

variable [PseudoMetricSpace X] {p : X → Site} {x : X} {gap : ℝ}

/-- The moving site has a silent shell and every exterior label reads
a site outside that shell. -/
structure Clear (s : ℕ) (l : ℝ) (o : Site) (p : X → Site) (x : X)
    (gap : ℝ) (r : ℕ) : Prop where
  center : (latticeRadius (p x - o) : ℝ) + r ≤ l * s
  far : ∀ y, gap ≤ dist x y → r ≤ latticeRadius (p y - p x)

theorem Reweight.predict (hw : Reweight ν D b s l o U w) (hc : Clear s l o p x gap r)
    {F : SpinConfiguration → ℝ} {f : State D → ℝ}
    (hf : ∀ σ, f (readPattern (stencil D) σ) = F σ) (h : Exterior ν (p x) r F M) :
    Prediction (weights ν D b s l o U w) (field ν D s p) x gap f M := by
  obtain ⟨A, ha, he⟩ := Exterior.replace h hf
  refine ⟨A, ha, fun a m y hy => ?_⟩
  let H (ω : State D) := (kernel (outer D b s l o ω) (U a) /
    Observation.Mixture.density (prior ν D) (outer D b s l o) (U a) * w a ω) *
    ∏ i, field ν D s p ω (y i)
  have hv (ω τ : State D) (ht : tag D (p x) r ω = tag D (p x) r τ) : H ω = H τ := by
    have hew := hw.outside a ω τ (fun i hi => tag_eq ht i (outside_center hc.center hi))
    unfold H
    rw [outer_eq hc.center ht, hew]
    apply congrArg (HMul.hMul _)
    exact Finset.prod_congr rfl fun i _ => by
      simp only [field, spinValue, read_tag ht (hc.far _ (hy i))]
  have heq (g : State D → ℝ) : weightedMoment (weights ν D b s l o U w a) g
      (field ν D s p) y = ∑ ω, prior ν D ω * g ω * H ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [weights_eq]
    unfold H
    ring
  rw [heq, heq, he H hv]

end StressTensor.Affine.Collision
end
