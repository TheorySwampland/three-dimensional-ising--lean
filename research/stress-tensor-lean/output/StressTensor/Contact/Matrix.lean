module

public import StressTensor.Contact.Polarization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the two fixed polarizations into a uniform estimate
over a bounded set of symmetric trace-free matrix values. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel diagonalTest faceTest permute)
open StressTensor.Measurement (shear symmetricProbe)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {p : Filter ℝ}
    {F G : Score} {A : Tensor} {u v : Cutoff} {M B : ℝ}

theorem five_tests (q : Tensor →ₗ[ℝ] ℝ) (hM : 0 < M)
    (hA : ∀ i j, |A i j| ≤ M) (hs : A.IsSymm) (ht : A.trace = 0)
    (h₁ : |q (diagonalTest 0 2)| ≤ B) (h₂ : |q (diagonalTest 1 2)| ≤ B)
    (h₃ : |q (faceTest 0 1)| ≤ B) (h₄ : |q (faceTest 0 2)| ≤ B)
    (h₅ : |q (faceTest 1 2)| ≤ B) : |q A| ≤ 10 * M * B := by
  have hmul {X : Tensor} {x : ℝ} (hx : |x| ≤ 2*M) (hy : |q X| ≤ B) :
      |q (x • X)| ≤ 2*M*B := by
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have hdiag (i : Fin 3) : |A i i| ≤ 2*M := by linarith only [hA i i,hM]
  have hface (i j : Fin 3) : |2*A i j| ≤ 2*M := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hA i j) (by norm_num)
  conv_lhs => rw [Unit.polarization_decomposition A hs ht]
  simp only [map_add]
  have hsum {x y X Y : ℝ} (h : |x| ≤ X) (h' : |y| ≤ Y) :
      |x+y| ≤ X+Y := (abs_add_le _ _).trans (add_le_add h h')
  exact (hsum (hsum (hsum (hsum (hmul (hdiag _) h₁) (hmul (hdiag _) h₂))
      (hmul (hface _ _) h₃)) (hmul (hface _ _) h₄)) (hmul (hface _ _) h₅)).trans_eq (by ring)

def MatrixSmall (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (F G : Score) (u v : Cutoff) (p : Filter ℝ) : Prop :=
  ∀ (m : ℕ) {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ ρ in p, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, 1 ≤ a*(n:ℝ) → a*(n:ℝ) ≤ L →
      ∀ w : Fin m → Site → ℝ, Packet w a (z a : ℝ) M →
      ∀ A : Tensor, (∀ i j, |A i j| ≤ M) → A.IsSymm → A.trace = 0 →
        |readingCut ν (F A a⁻¹) w n (u ρ a) - readingCut ν (G A a⁻¹) w n (v ρ a)| ≤ ε*a^3

theorem matrix_small (hf : LinearScore F) (hg : LinearScore G)
    (hc : ∀ j : Channel, Small ν z (F j.polarization) (G j.polarization) u v p) :
    MatrixSmall ν z F G u v p := by
  have hd : Small ν z (F shear) (G shear) u v p := hc .bond
  have hs : Small ν z (F (symmetricProbe 1)) (G (symmetricProbe 1)) u v p := hc .face
  have he (i j : Fin 3) (hij : i ≠ j) :
      Small ν z (F (diagonalTest i j)) (G (diagonalTest i j)) u v p ∧
      Small ν z (F (faceTest i j)) (G (faceTest i j)) u v p := by
    obtain ⟨b,hb,hi,hj⟩ := Mirror.axes hij
    have hx := hd.rotate hf hg b hb
    have hy := hs.rotate hf hg b hb
    rw [Unit.permute_diagonal,hi,hj] at hx
    rw [Unit.permute_face,hi,hj] at hy
    exact ⟨hx,hy⟩
  obtain ⟨h₁,h₄⟩ := he 0 2 (by decide)
  obtain ⟨h₂,h₅⟩ := he 1 2 (by decide)
  have h₃ := (he 0 1 (by decide)).2
  intro m L M hL hM ε hε
  have hm := zero_lt_one.trans_le hM
  have hp : 0 < ε / (10*M) := by positivity
  filter_upwards [h₁ m hL hM _ hp,h₂ m hL hM _ hp,h₃ m hL hM _ hp,h₄ m hL hM _ hp,
    h₅ m hL hM _ hp] with ρ a₁ a₂ a₃ a₄ a₅
  filter_upwards [a₁,a₂,a₃,a₄,a₅] with a b₁ b₂ b₃ b₄ b₅ n hn hn' w hw A hA ha ht
  let q := hf.reading_linear ν a⁻¹ w n (u ρ a) - hg.reading_linear ν a⁻¹ w n (v ρ a)
  exact (five_tests q hm hA ha ht (b₁ n hn hn' w hw) (b₂ n hn hn' w hw)
    (b₃ n hn hn' w hw) (b₄ n hn hn' w hw) (b₅ n hn hn' w hw)).trans_eq (by field_simp)

end StressTensor.Contact
end
