module

public import StressTensor.Affine.Score
public import UniqueCFT.Lattice.Mirror.Translate

/-! Integer translations act on the spin inputs, keeping all masks
and observational weights fixed. After any linear compression the
two translated signal laws still coincide with the original one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Entropy
open UniqueCFT.Observation.Mixture UniqueCFT.Observation.Gaussian

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

/-- Read the translated spins in the existing finite halo. -/
def shifted (d : Site) : State D → Space D :=
  record (fun σ => rawSignal D b (fun x => σ (x + d)))

theorem shifted_read (d : Site) (hd : ∀ i ∈ D, i + d ∈ stencil D) (σ : SpinConfiguration) :
    shifted D b d (readPattern (stencil D) σ) = rawSignal D b (fun x => σ (x + d)) := by
  have hr : Reads (stencil D) (fun τ => rawSignal D b (fun x => τ (x + d))) := by
    intro τ τ' h
    exact signal_reads D b _ _ fun x hx => h _ (hd x hx)
  exact hr.record_eq σ

theorem shifted_law (d : Site) (hd : ∀ i ∈ D, i + d ∈ stencil D)
    (F : Space D → ℝ) :
    ∑ ω, prior ν D ω * F (shifted D b d ω) = ∑ ω, prior ν D ω * F (signal D b ω) := by
  have hs : SpinLocal D (fun σ => F (rawSignal D b σ)) :=
    fun σ τ h => congrArg F (signal_reads D b σ τ h)
  rw [← integral_state ν D (fun ω => F (shifted D b d ω)),
    ← integral_state ν D (fun ω => F (signal D b ω))]
  simp only [shifted_read D b d hd, signal_read]
  exact hs.integral_translate ν d

theorem shifted_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Space D → E) (d : Site) (hd : ∀ i ∈ D, i + d ∈ stencil D) :
    density (prior ν D) (P ∘ shifted D b d) = density (prior ν D) (P ∘ signal D b) :=
  funext fun y => shifted_law ν D b d hd (fun z => kernel (P z) y)

theorem plus_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Space D → E) (d : Fin 3) :
    density (prior ν D) (P ∘ shifted D b (Pi.single d 1)) =
      density (prior ν D) (P ∘ signal D b) :=
  shifted_density ν D b P _ (fun _ hi => plus_mem D hi d)

theorem minus_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Space D → E) (d : Fin 3) :
    density (prior ν D) (P ∘ shifted D b (-(Pi.single d 1))) =
      density (prior ν D) (P ∘ signal D b) :=
  shifted_density ν D b P _ (fun _ hi => by
    rw [← sub_eq_add_neg]
    exact minus_mem D hi d)

def translation (s : ℝ) (d : Fin 3) : Site → Point 2 := fun _ => s • Pi.single d 1

theorem direction_translation (s : ℝ) (d : Fin 3) :
    direction D b (translation s d) 0 =
      (s / 2) • (shifted D b (Pi.single d 1) - shifted D b (-(Pi.single d 1))) := by
  funext ω
  ext i
  have h (σ : SpinConfiguration) (y x : Site) : spinValue (fun w => σ (w + y)) x = spinValue σ (x+y) := rfl
  simp [h, translation, direction, shifted, rawSignal, record, rawDirection, change,
    Pi.single_apply, Ward.spinDifference, ite_mul, mul_ite, sub_eq_add_neg]
  ring

theorem projected_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Space D →ₗ[ℝ] E) (s : ℝ) (d : Fin 3) :
    P ∘ direction D b (translation s d) 0 =
      (s / 2) • ((P ∘ shifted D b (Pi.single d 1)) -
        (P ∘ shifted D b (-(Pi.single d 1)))) := by
  rw [direction_translation]
  ext ω
  simp

end StressTensor.Affine.Translation
end
