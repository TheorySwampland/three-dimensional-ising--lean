module

public import StressTensor.Affine.Noise
public import StressTensor.Affine.Signal

/-! Restricting a finite spin observation to an arbitrary set of observed
sites is the same as setting all other amplitudes to zero. The prior and
the set of stencil spins are unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Transfer

variable {D : Finset Site} (S : Finset ↥D) (b : Site → ℝ)

def mask (i : Site) : ℝ := if i ∈ S.image Subtype.val then b i else 0

@[simp] theorem mask_apply (i : ↥D) :
    mask S b i.val = if i ∈ S then b i.val else 0 := by
  have h : i.val ∈ S.image Subtype.val ↔ i ∈ S := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨j, hj, he⟩ => (Subtype.ext he : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  simp only [mask, h]

theorem mask_sq_le (i : Site) : mask S b i ^ 2 ≤ b i ^ 2 := by
  unfold mask
  split
  · exact le_rfl
  simp [sq_nonneg]

theorem mask_bound {c : ℝ} (h : ∀ i ∈ D, b i ^ 2 ≤ c) :
    ∀ i ∈ D, mask S b i ^ 2 ≤ c :=
  fun i hi => (mask_sq_le S b i).trans (h i hi)

theorem select_signal (ω : State D) :
    select S (signal D b ω) 0 = signal D (mask S b) ω := by
  ext i
  by_cases hi : i ∈ S <;> simp [signal, record, rawSignal, hi]

theorem select_direction (u : Site → Point 2) (γ : Site → ℝ) (ω : State D) :
    select S (direction D b u γ ω) 0 = direction D (mask S b) u γ ω := by
  ext i
  by_cases hi : i ∈ S <;> simp [direction, record, rawDirection, hi]

theorem exists_mask {c : ℝ} (h : ∀ i ∈ D, b i ^ 2 ≤ c) :
    ∃ b' : Site → ℝ, (∀ i ∈ D, b' i ^ 2 ≤ c) ∧
      (fun ω => select S (signal D b ω) 0) = signal D b' :=
  ⟨mask S b, mask_bound S b h, funext (select_signal S b)⟩

end StressTensor.Affine.Amplified
end
