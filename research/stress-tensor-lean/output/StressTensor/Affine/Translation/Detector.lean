module

public import StressTensor.Affine.Translation.Switch
public import StressTensor.Ward.Observed
public import StressTensor.Ward.Separation

/-! If the selected detector weight is constant on every low-mode
block, the full Wick polynomial is a low-mode test. No expansion of
the polynomial and no loss in the number of magnetic legs is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Sharp (cellMean cellMean_const mem_cell)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ] {π : ↥D → κ}
    {S : Finset ↥D} {m : ℕ} {s : ℕ} {v : Fin m → Site → ℝ}

theorem block_const {q : Space D} (h : ∀ i j, π i = π j → q i = q j) :
    block π q = q := by
  ext i
  rw [block_apply]
  refine Eq.trans ?_ (cellMean_const π (q i) i)
  unfold cellMean
  exact congrArg (· / _) (Finset.sum_congr rfl fun j hj => h j i ((mem_cell π).mp hj))

theorem inner_select (q w z : Space D) :
    ⟪q, select S w z⟫ = ⟪select S q 0, w⟫ + ⟪select S 0 q, z⟫ := by
  simp only [PiLp.inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]

theorem sample_reads_low (ν : CriticalState) (s : ℕ)
    (h : ∀ k, ∀ i j : ↥D, π i = π j →
      (if i ∈ S then v k i.val else 0) = (if j ∈ S then v k j.val else 0)) :
    ReadsLow π S (Ward.sample D (strength ν s) v) := by
  intro i w z
  let q := fun k => Ward.detector D (strength ν s) (v k)
  have hp (k) : block π (select S (q k) 0) = select S (q k) 0 := by
    refine block_const (fun x y hxy => ?_)
    simpa only [q, select_apply, PiLp.zero_apply, Ward.detector_apply, strength,
      ite_div, zero_div] using congrArg (· / UniqueCFT.Sharp.amplitude ν s) (h k x y hxy)
  refine Ward.polynomial_congr_inner q (fun k => ?_) _
  simp only [switchPair, inner_add_right, inner_select, ← block_adjoint π (select S (q k) 0),
    hp]

theorem sample_integral (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (u : Site → QFTInfra.Foundation.Point 2) (v : Fin m → Site → ℝ) :
    (∫ x, sampleScore ν b S u x * Ward.sample D b v x ∂law ν D) =
      ∫ σ, ∫ w, score ν D b u 0 (report D b S σ w) * Ward.observed D b v σ w
        ∂Ward.noise D ∂ν.val.toMeasure := by
  have hi := (sampleScore_l2 ν b S u).integrable_mul (Ward.sample_l2 ν D b v)
  refine (Ward.law_integral ν D hi).trans ?_
  simp only [Pi.mul_apply, Ward.sample_spin, sampleScore, observation, signal_read, report]

end StressTensor.Affine.Translation
end
