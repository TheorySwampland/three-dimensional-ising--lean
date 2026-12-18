module

public import StressTensor.Ward.Cut
public import StressTensor.Contact.Coarse
public import Mathlib.Order.Filter.Curry

/-! The two scales are ordered. First decrease the mesh at fixed
physical width, then let that width tend to zero. No rate of convergence
of the magnetic limit is used to pass a fixed-width cancellation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (coarseSide coarseSide_pos coarseCutoff coarse physicalBox)
open scoped Topology

def scales : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))

def Vanishes (F : ℝ → ℝ → ℝ) := Tendsto (fun p => F p.1 p.2) scales (𝓝 0)

variable {F G : ℝ → ℝ → ℝ}

theorem vanishes_iff : Vanishes F ↔
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), |F h a| ≤ ε := by
  constructor
  · intro ht ε he
    have hu := Metric.tendsto_nhds.mp ht ε he
    exact (eventually_curry_iff.mp hu).mono fun _ h => h.mono fun _ ha => by
      simpa only [Real.dist_eq,sub_zero] using ha.le
  intro ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  apply eventually_curry_iff.mpr
  exact (ht (ε/2) (half_pos he)).mono fun _ h => h.mono fun _ ha => by
    simpa only [Real.dist_eq,sub_zero] using ha.trans_lt (half_lt_self he)

theorem Vanishes.fixed (h : ∀ᶠ w in 𝓝[>] (0:ℝ), Tendsto (F w) (𝓝[>] 0) (𝓝 0)) :
    Vanishes F := Tendsto.curry (f := F) h

theorem Vanishes.independent {f : ℝ → ℝ} (h : Vanishes (fun _ => f)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  intro S hS
  have hu : ∀ᶠ _h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), f a ∈ S := h hS
  obtain ⟨_,he⟩ := hu.exists
  exact he

theorem Vanishes.add (hf : Vanishes F) (hg : Vanishes G) :
    Vanishes (fun h a => F h a + G h a) := by
  unfold Vanishes at hf hg ⊢
  simpa only [add_zero] using hf.add hg

theorem Vanishes.sub (hf : Vanishes F) (hg : Vanishes G) :
    Vanishes (fun h a => F h a - G h a) := by
  unfold Vanishes at hf hg ⊢
  simpa only [sub_zero] using hf.sub hg

theorem Vanishes.congr (hf : Vanishes F)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), F h a = G h a) :
    Vanishes G := Tendsto.congr' (eventually_curry_iff.mpr he) hf

variable {m : ℕ} (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R : ℝ)

def grid (U : ℝ → Site → Variation) (h a : ℝ) :=
  averaged ν (physicalBox R a) (coarseSide h a⁻¹) z a f (U a)

theorem grid_split (w : ℝ) (v : Fin 3 → RealTest) (h a : ℝ)
    (ha : 0 < a) (hc : Covers (physicalBox R a) a f) :
    sourceMoment ν z w a v f =
      grid ν z f R (physical (project (strain v))) h a +
      grid ν z f R (physical (rotation v)) h a +
      grid ν z f R (fun a => dilation a w v) h a +
      grid ν z f R (fun a => rigid a v) h a +
      grid ν z f R (fun a => quadratic a w v) h a +
      grid ν z f R (fun a => remainder a w v) h a := by
  have hs := coarseSide_pos h a⁻¹
  have he : (fun _ : Site => deformation a w v) = physical (project (strain v)) a +
      physical (rotation v) a + dilation a w v + rigid a v + quadratic a w v + remainder a w v :=
    funext (deformation_split ha w v)
  rw [← averaged_displacement ν _ _ _ _ _ hs ha hc, he]
  simp only [grid, averaged_add ν _ _ z a f hs hc]

end StressTensor.Ward
end
