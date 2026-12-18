module

public import StressTensor.Ward.Limit
import StressTensor.Template

/-! The two-scale comparison closes the full Ward identity. In the
rotational and scalar channels the fine-mesh limit is allowed to be
qualitative at each fixed width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (coarseCutoff coarse physicalBox affineCut)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {W : WightmanFamily 2} {T : StressInsertion} {Δ R ω : ℝ}
    {m : ℕ} {f : Fin m → RealTest} {v : Fin 3 → RealTest}

def cutoff (ω h : ℝ) := 4 * coarseCutoff ω h * h

def exterior (ν : CriticalState) (z : ℝ → NormalizationFactor) (ω : ℝ)
    (H : Point 2 → Tensor) (f : Fin m → RealTest) (h a : ℝ) :=
  affineCut ν z (coarse ν ω h) H f (cutoff ω h) a

def Calibration (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (ω : ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
      Vanishes (fun h a => smearedMoment ν z ℓ a H f - exterior ν z ω H f h a)

structure Cancellation (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (Δ R : ℝ) (f : Fin m → RealTest) (v : Fin 3 → RealTest) : Prop where
  skew : Vanishes (grid ν z f R (physical (rotation v)))
  scalar : Vanishes (grid ν z f R (fun a => dilation a Δ v))
  shift : Vanishes (grid ν z f R (fun a => rigid a v))
  quadratic : Vanishes (grid ν z f R (fun a => Ward.quadratic a Δ v))
  tail : Vanishes (grid ν z f R (fun a => remainder a Δ v))

def ShearComparison (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (R ω : ℝ) (H : Point 2 → Tensor) (f : Fin m → RealTest) : Prop :=
  Vanishes (fun h a => grid ν z f R (physical H) h a - exterior ν z ω H f h a)

theorem Cancellation.balance (h : Cancellation ν z Δ R f v)
    (hc : ∀ a, 0 < a → Covers (physicalBox R a) a f)
    (ht : Vanishes (fun h a => smearedMoment ν z ℓ a (project (strain v)) f -
      exterior ν z ω (project (strain v)) f h a))
    (hs : ShearComparison ν z R ω (project (strain v)) f) :
    Tendsto (fun a => smearedMoment ν z ℓ a (strain v) f - sourceMoment ν z Δ a v f)
      (𝓝[>] 0) (𝓝 0) := by
  have hsum := (((((ht.sub hs).sub h.skew).sub h.scalar).sub h.shift).sub h.quadratic).sub h.tail
  apply Vanishes.independent
  refine hsum.congr (.of_forall fun h' => ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have he : smearedMoment ν z ℓ a (project (strain v)) f =
      smearedMoment ν z ℓ a (strain v) f := by
    simp only [smearedMoment, project, contract_traceless_part]
  rw [he, grid_split ν z f R Δ v h' a ha (hc a ha)]
  ring

theorem ward_of_two_scale (h : IsMagneticCFTLimit ν z μ W Δ)
    (hT : HasSmearedLimit ν z ℓ T) (ht : Calibration ν z ℓ ω)
    (hc : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
      ∀ v : Fin 3 → RealTest, IsCompactFamily v →
        ∃ R, (∀ a, 0 < a → Covers (physicalBox R a) a f) ∧
          Cancellation ν z Δ R f v ∧ ShearComparison ν z R ω (project (strain v)) f) :
    HasWardIdentity μ Δ T := by
  apply (ward_iff_balance h.1 hT).mpr
  intro m f hf v hv
  obtain ⟨R,hR,hv',hs⟩ := hc m f hf v hv
  exact hv'.balance hR (ht m f hf _ (project_test (strain_test hv)) (project_trace _)) hs

end StressTensor.Ward
end
