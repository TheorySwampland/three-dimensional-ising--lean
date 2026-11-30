module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourier phases for matrix-valued kernels

The spatial Fourier character is absorbed into the coefficients of a finite Gram
form. The product of the spatial and matrix index types allows the same test to
cover both families of indices.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ComplexOrder

namespace NonzeroQFT

/-- The Fourier character with negative sign and angular frequency `p`. -/
def spectralPacketPhase (p y : Fin 2 → ℝ) : ℂ :=
  Complex.exp ((↑(-(∑ i, p i * y i) : ℝ) : ℂ) * Complex.I)

@[fun_prop]
theorem continuous_spectralPacketPhase (p : Fin 2 → ℝ) :
    Continuous (spectralPacketPhase p) := by
  unfold spectralPacketPhase
  simp only [Fin.sum_univ_two]
  fun_prop

@[simp]
theorem norm_spectralPacketPhase (p y : Fin 2 → ℝ) : ‖spectralPacketPhase p y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem spectralPacketPhase_sub (p x y : Fin 2 → ℝ) :
    star (spectralPacketPhase p y) * spectralPacketPhase p x = spectralPacketPhase p (x - y) := by
  rw [spectralPacketPhase, spectralPacketPhase, spectralPacketPhase, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Complex.ofReal_neg, Complex.ofReal_sub]
  ring

/-- Twisting by a spatial Fourier character preserves positivity of the matrix-valued
Gram form, after contraction against a fixed vector in the matrix index. -/
theorem spectralPacket_phase_gram {ι : Type} [Fintype ι]
    {K : ι → ι → (Fin 2 → ℝ) → ℂ}
    (h : ∀ (κ : Type) [Fintype κ] (a : κ → ι) (x : κ → (Fin 2 → ℝ)) (u : κ → ℂ),
      0 ≤ ∑ r, ∑ t, star (u r) * u t * K (a r) (a t) (x t - x r))
    (c : ι → ℂ) (p : Fin 2 → ℝ) (κ : Type) [Fintype κ]
    (x : κ → (Fin 2 → ℝ)) (d : κ → ℝ) :
    0 ≤ ∑ r, ∑ s, (d r * d s) • (∑ i, ∑ j, star (c i) * c j *
      (spectralPacketPhase p (x r - x s) * K i j (x r - x s))) := by
  let u (q : κ × ι) : ℂ := (d q.1 : ℂ) * c q.2 * spectralPacketPhase p (-x q.1)
  have hGram := h (κ × ι) Prod.snd (fun q => -x q.1) u
  simp only [Fintype.sum_prod_type] at hGram
  refine hGram.trans_eq ?_
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsub : -x s - -x r = x r - x s := by abel
  have hphase := spectralPacketPhase_sub p (-x s) (-x r)
  rw [hsub] at hphase
  have hstar : star (d r : ℂ) = (d r : ℂ) := Complex.conj_ofReal _
  simp only [u, hsub, star_mul, hstar, Complex.ofReal_mul, ← hphase]
  ring

end NonzeroQFT
