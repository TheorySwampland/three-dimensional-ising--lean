module

public import StressTensor.Ward.Contact
public import StressTensor.Ward.Test
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import StressTensor.Template

/-! Translation contacts in the zero-gain convention of (1.11) and
the traceless convention in the challenge. In the former convention
the local trace carries the negative magnetic contact. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

abbrev Reading := (m : ℕ) → (Point 2 → Tensor) → (Fin m → RealTest) → ℝ

/-- Linearity on symmetric compact tests is sufficient. -/
def IsLinearReading (S : Reading) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H G : Point 2 → Tensor, IsTensorTest H → IsTensorTest G → ∀ c : ℝ,
      S m (fun x => H x - c • G x) f = S m H f - c * S m G f

/-- Displacement with zero amplitude gain. -/
def IsTranslation (μ : FieldLaw) (S : Reading) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      S m (strain v) f = response μ 0 v f

/-- The local trace of the same displacement insertion with all magnetic
contacts retained. This clause concerns every compact scalar window. -/
def IsTraceContact (μ : FieldLaw) (Δ : ℝ) (S : Reading) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ ρ : RealTest, HasCompactSupport (ρ : Point 2 → ℝ) →
      S m (fun x => ρ x • (1 : Tensor)) f = -Δ * contact μ ρ f

/-- The full reading of the traceless lattice template is the traceless
part of the zero-gain insertion. -/
def IsProjection (S : Reading) (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → T.smeared m H f = S m (project H) f

/-- Only the traceless part of the zero-gain insertion is sampled on the lattice. -/
def HasTracelessLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (S : Reading) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
      Tendsto (fun a => smearedMoment ν z ℓ a H f) (𝓝[>] 0) (𝓝 (S m H f))

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {ℓ : ℝ × ℝ} {Δ : ℝ} {S : Reading} {T : StressInsertion}

theorem scalar_window {ρ : RealTest} (hρ : HasCompactSupport (ρ : Point 2 → ℝ)) :
    IsTensorTest (fun x => ρ x • (1 : Tensor)) := by
  refine ⟨hρ.smul_right (f' := fun _ => (1 : Tensor)), ?_, ?_⟩
  · intro x
    show (ρ x • (1 : Tensor)).transpose = _
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  · exact fun i j => (ρ.smooth _).mul (contDiff_const (c := (1 : Tensor) i j))

theorem HasTracelessLimit.projected (h : HasTracelessLimit ν z ℓ S) (m : ℕ)
    (f : Fin m → RealTest) (hf : IsCompactFamily f) (H : Point 2 → Tensor)
    (hH : IsTensorTest H) :
    Tendsto (fun a => smearedMoment ν z ℓ a H f) (𝓝[>] 0) (𝓝 (S m (project H) f)) := by
  refine (h m f hf _ (project_test hH) (project_trace H)).congr fun a => ?_
  simp only [smearedMoment, project, contract_traceless_part]

theorem HasTracelessLimit.projection (h : HasTracelessLimit ν z ℓ S)
    (ht : HasSmearedLimit ν z ℓ T) : IsProjection S T :=
  fun m f hf H hH => tendsto_nhds_unique (ht m f hf H hH) (h.projected m f hf H hH)

theorem HasTracelessLimit.full (h : HasTracelessLimit ν z ℓ S) (hp : IsProjection S T) :
    HasSmearedLimit ν z ℓ T := by
  intro m f hf H hH
  rw [hp m f hf H hH]
  exact h.projected m f hf H hH

/-- At an arbitrary velocity, projection of the displacement response
adds precisely the gain Δ times div(v)/3 in each magnetic slot. -/
theorem projected_response (hi : IntegrableFieldProducts μ)
    (hlin : IsLinearReading S) (ht : IsTranslation μ S) (hc : IsTraceContact μ Δ S)
    {m : ℕ} {f : Fin m → RealTest} (hf : IsCompactFamily f) {v : Fin 3 → RealTest}
    (hv : IsCompactFamily v) :
    S m (project (strain v)) f = response μ Δ v f := by
  rw [project_strain, hlin m f hf _ _ (strain_test hv) (scalar_window (div_compact hv)),
    ht m f hf v hv, hc m f hf _ (div_compact hv), response_gain hi Δ]
  ring

/-- General compact velocities and arbitrary overlaps, in the exact
convention of the stress-energy tensor challenge. -/
theorem ward_of_projection (h : IsMagneticCFTLimit ν z μ R Δ) (hlin : IsLinearReading S)
    (ht : IsTranslation μ S) (hc : IsTraceContact μ Δ S) (hp : IsProjection S T) :
    HasWardIdentity μ Δ T := by
  intro m f hf v hv
  rw [hp m f hf _ (strain_test hv)]
  exact projected_response (integrable_products h.1) hlin ht hc hf hv

theorem ward_of_traceless_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hlin : IsLinearReading S)
    (ht : IsTranslation μ S) (hc : IsTraceContact μ Δ S)
    (h₀ : HasTracelessLimit ν z ℓ S) (hT : HasSmearedLimit ν z ℓ T) :
    HasWardIdentity μ Δ T :=
  ward_of_projection h hlin ht hc (h₀.projection hT)

end StressTensor.Ward
end
