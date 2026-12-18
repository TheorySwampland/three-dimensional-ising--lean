module

public import StressTensor.Local.Grid.Along
public import StressTensor.Local.Embed
public import StressTensor.Local.Strong
public import StressTensor.Affine.Noise

/-!
Both Gaussian reports share one spin pattern.  Each component uses its
own copy of physical Lebesgue L².  The joint reference space for two
meshes is only the span of their finite sensor ranges.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open StressTensor.Affine (Space signal prior strength select)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

abbrev E (D : Finset Site) := WithLp 2 (Space D × Space D)
abbrev H := WithLp 2 (Physical × Physical)
abbrev pure (D : Finset Site) := stdGaussian (E D)

section Site

variable {s M : ℕ} {D : Finset Site} (hD : D ⊆ Box s M)

def U : Space D →ₗᵢ[ℝ] Physical := (siteLift s M).comp (Local.embed hD)

def lift : E D →ₗᵢ[ℝ] H where
  toFun y := WithLp.toLp 2 (U hD y.fst,U hD y.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (map_add (U hD) x.fst y.fst) (map_add (U hD) x.snd y.snd)
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (map_smul (U hD) c x.fst) (map_smul (U hD) c x.snd)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (U hD x.fst,U hD x.snd)‖ ^ 2 = ‖x‖ ^ 2
    simp only [WithLp.prod_norm_sq_eq_of_L2,WithLp.fst,WithLp.snd,LinearIsometry.norm_map]

theorem lift_fst (y : E D) : (lift hD y).fst = U hD y.fst := rfl
theorem lift_snd (y : E D) : (lift hD y).snd = U hD y.snd := rfl

def p (ν : CriticalState) (s : ℕ) (D : Finset Site) (y : E D) : ℝ :=
  density (prior ν D) (signal D (strength ν s)) y.fst

def q (ν : CriticalState) (s : ℕ) (T : Finset ↥D) (y : E D) : ℝ :=
  density (prior ν D) (signal D (strength ν s)) (select T y.fst y.snd)

end Site

variable {s : ℕ → ℕ} {M : ℕ} {D : ℕ → Finset Site} (hD : ∀ n, D n ⊆ Box (s n) M)

abbrev Common (m n : ℕ) := commonSpace (lift (hD m)) (lift (hD n))
abbrev left (m n : ℕ) := leftSensor (lift (hD m)) (lift (hD n))
abbrev right (m n : ℕ) := rightSensor (lift (hD m)) (lift (hD n))
abbrev first (m n : ℕ) (y : Common hD m n) := readProjection (left hD m n) y
abbrev last (m n : ℕ) (y : Common hD m n) := readProjection (right hD m n) y
abbrev reference (m n : ℕ) := stdGaussian (Common hD m n)

theorem first_law (m n : ℕ) :
    MeasurePreserving (first hD m n) (reference hD m n) (pure (D m)) :=
  measurePreserving_readProjection (left hD m n)

theorem last_law (m n : ℕ) :
    MeasurePreserving (last hD m n) (reference hD m n) (pure (D n)) :=
  measurePreserving_readProjection (right hD m n)

end StressTensor.Local.Grid.Double
