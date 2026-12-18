module

public import StressTensor.Kernel.Conditional

/-! Shell-to-shell transfer and weak extraction for local probes. The
raw observable need not be bounded at the physical scaling. It suffices
to bound one already projected reading at a strictly smaller radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric Submodule QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Mixing
open UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b m t M : ℝ} {n : ℕ}
    {u : ℕ → Lp ℝ 2 (law μ)} {x : Lp ℝ 2 μ.toMeasure}

/-- The outermost observed layer at a fixed physical radius t. -/
abbrev surface (a : ℕ → ℝ) (o : ℕ → Site) (t : ℝ) (j : ℕ) :=
  shell (o j) (⌊t / a j⌋₊ + 1)

abbrev forecast (r : Realization ν p a μ) (o : ℕ → Site) (t : ℝ) (j : ℕ) :=
  (spinSpace (r.measure j) (surface a o t j)).starProjection

theorem surface_subset (ha : IsVanishingMesh a) (o : ℕ → Site)
    (hb : 0 < b) (hm : b < m) :
    ∀ᶠ n in atTop, surface a o b n ⊆ inner a o m n := by
  filter_upwards [ha.2.eventually_lt_const (sub_pos.mpr hm)] with n hn
  intro i hi
  rw [mem_inner, mem_shell.mp hi, Nat.le_floor_iff (div_nonneg (hb.trans hm).le (ha.1 n).le),
    le_div_iff₀' (ha.1 n), Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have h := (le_div_iff₀' (ha.1 n)).mp (Nat.floor_le (div_nonneg hb.le (ha.1 n).le))
  linarith only [h, hn]

theorem spin_mono (r : Realization ν p a μ) {S T : Finset Site} {n : ℕ} (h : S ⊆ T) :
    spinSpace (r.measure n) S ≤ spinSpace (r.measure n) T := by
  intro v hv
  obtain ⟨f, hf⟩ := recordSpace_read (measurable_record (r.measure n) S) _ hv
  have ht : SpinLocal S (f ∘ readPattern S) :=
    fun σ τ he => congrArg f (reads_pattern S σ τ he)
  exact mem_spin r (ht.mono h) hf

theorem forecast_mem (r : Realization ν p a μ)
    (o : ℕ → Site) (hb : 0 < b) (hm : b < m)
    (u : ℕ → Lp ℝ 2 (law μ)) :
    ∀ᶠ n in atTop, forecast r o b n (u n) ∈ spinSpace (r.measure n) (inner a o m n) :=
  (surface_subset r.limit.1 o hb hm).mono fun n h =>
    spin_mono r h ((spinSpace (r.measure n) _).starProjection_apply_mem _)

theorem tower (r : Realization ν p a μ) (o : ℕ → Site) (ht : b ≤ t)
    {S : Finset Site} {F : SpinConfiguration → ℝ} {v : Lp ℝ 2 (law μ)}
    (hf : SpinLocal S F) (hv : v =ᵐ[law μ] fun ω => F (r.spin n ω))
    (hS : S ⊆ inner a o b n) :
    forecast r o t n (forecast r o b n v) = forecast r o t n v := by
  refine (eq_starProjection_of_mem_of_inner_eq_zero
    ((spinSpace (r.measure n) (surface a o t n)).starProjection_apply_mem v) ?_)
  intro w hw
  obtain ⟨g, hg⟩ := recordSpace_read (measurable_record (r.measure n) (surface a o t n)) w hw
  have hG : SpinLocal (surface a o t n) (g ∘ readPattern (surface a o t n)) :=
    fun σ τ h => congrArg g (reads_pattern _ σ τ h)
  have hsep := separates_shell ν (o := o n) (s := ⌊b / a n⌋₊ + 1)
    (A := S) (B := surface a o t n)
    (fun _ h => Nat.lt_succ_of_le (mem_inner.mp (hS h))) (fun _ h => by
      rw [mem_shell.mp h]
      exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right ht (r.limit.1.1 n).le)))
  have hl := recordPrediction_local ν.val S (surface a o b n) F
  have he := spin_projection_predicts (r.measure n) (surface a o b n) hf hv
  rw [inner_sub_left, ← sub_eq_zero.mp (show ⟪v, w⟫ -
      ⟪(spinSpace (r.measure n) (surface a o t n)).starProjection v, w⟫ = 0 by
        rw [← inner_sub_left]
        exact starProjection_inner_eq_zero v w hw), sub_eq_zero,
    inner_of_sample (r.measure n) (Reads.measurable hl) (Reads.measurable hG) he hg,
    inner_of_sample (r.measure n) (Reads.measurable hf) (Reads.measurable hG) hv hg]
  exact recordPrediction_separated ν hsep hf hG

theorem transfer_layers (r : Realization ν p a μ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (hm : b < m) (ht : m < t)
    (hA : Records r (inner a o m) (ball z m))
    (hB : Records r (outer a o t) {w | t < dist w z})
    (hw : Weak (bulkMap μ) (fun n => forecast r o b n (u n)) x)
    (hu : ∀ᶠ n in atTop, ‖forecast r o b n (u n)‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o b n)) :
    Tendsto (fun n => forecast r o t n (u n)) atTop
      (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) := by
  refine (shell_of_records r ho (hb.trans hm) ht hA hB hw hu (forecast_mem r o hb hm u)).congr' ?_
  filter_upwards [hl] with n hn
  obtain ⟨f, hf⟩ := recordSpace_read (measurable_record (r.measure n) (inner a o b n)) _ hn
  have lt : SpinLocal (inner a o b n) (f ∘ readPattern (inner a o b n)) :=
    fun σ τ h => congrArg f (reads_pattern _ σ τ h)
  exact tower r o (hm.trans ht).le lt hf (Finset.Subset.refl _)

end StressTensor.Kernel
end
