module

public import StressTensor.Reflection.Site
public import UniqueCFT.Lattice.Mirror.Translate
public import NonzeroQFT.ReflectionSplit
import NonGaussianQFT.Sliding.Difference

/-! Translating finite spin readings into the positive half-space.
Stationarity reduces the reflected pairing to the sum of the depths.
Reflection positivity makes its diagonal convex, and boundedness at
a single mesh then forces monotonicity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise.Lattice

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (timeMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
open StressTensor.Reflection (mirror)

variable {S T : Finset Site} {F G : SpinConfiguration → ℝ}

def step (n : ℕ) : Site := Pi.single 0 (n : ℤ)

/-- Both readings may have arbitrary finite support. -/
def depthPair (ν : CriticalState) (F G : SpinConfiguration → ℝ) (i j : ℕ) : ℝ :=
  ∫ σ, F (fun x => σ (mirror (x + step i))) * G (fun y => σ (y + step j)) ∂ν.val.toMeasure

private theorem local_pull (hf : SpinLocal S F) (e : Site → Site) :
    SpinLocal (S.image e) (fun σ => F (fun x => σ (e x))) :=
  fun _ _ h => hf _ _ fun _ hx => h _ (Finset.mem_image_of_mem e hx)

/-- Shifting the middle plane leaves the separation unchanged. -/
theorem depth_pair_eq (ν : CriticalState) (hf : SpinLocal S F) (hg : SpinLocal T G)
    {i j k l : ℕ} (h : i + j = k + l) :
    depthPair ν F G i j = depthPair ν F G k l := by
  let d : Site := Pi.single 0 ((k : ℤ) - i)
  have he := ((local_pull hf fun x => mirror (x + step k)).product
    (local_pull hg fun y => y + step l)).integral_translate ν d
  have hleft (x : Site) : mirror (x + step k) + d = mirror (x + step i) := by
    funext b
    by_cases hb : b = 0 <;> simp [mirror, step, d, hb]
    omega
  have hright (x : Site) : x + step l + d = x + step j := by
    funext b
    by_cases hb : b = 0 <;> simp [step, d, hb]
    omega
  simpa only [depthPair, shiftReading, hleft, hright] using he

/-- Positive-time dependence, independent of the choice of finite support. -/
def Positive (F : SpinConfiguration → ℝ) : Prop :=
  ∀ σ τ, (∀ x : Site, 0 < x 0 → σ x = τ x) → F σ = F τ

private def path (F : SpinConfiguration → ℝ) (hc : Continuous F) (hp : Positive F)
    (n : ℕ) : Observable timeMirror where
  obs σ := F (fun x => σ (x + step n))
  cont := hc.comp (continuous_pi fun x => continuous_apply (x + step n))
  depends σ τ h := hp _ _ fun x hx => h (x + step n) (by
    change 0 < (x + step n) 0
    rw [Pi.add_apply, step, Pi.single_eq_same]
    exact add_pos_of_pos_of_nonneg hx (Int.natCast_nonneg _))

private theorem diagonal_bounded (ν : CriticalState) (hc : Continuous F) :
    ∃ C : ℝ, ∀ n, depthPair ν F F n n ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb (σ : SpinConfiguration) : |F σ| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC σ (Set.mem_univ _)
  refine ⟨C * C, fun n => (le_abs_self _).trans ?_⟩
  unfold depthPair
  rw [← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le (μ := ν.val.toMeasure)
    (f := fun σ => F (fun x => σ (mirror (x + step n))) * F (fun y => σ (y + step n)))
    (integrable_const (C * C)) (Filter.Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb σ)))
  simpa using hi

/-- Any finite continuous positive-time reading has decreasing reflection
norm. The bound used to obtain convexity need not survive a mesh limit. -/
theorem depth_antitone (ν : CriticalState) (hf : SpinLocal S F) (hc : Continuous F)
    (hp : Positive F) : Antitone fun n => depthPair ν F F n n := by
  obtain ⟨C, hC⟩ := diagonal_bounded ν hc
  refine antitone_of_convex_bounded hC ?_
  apply (reflected_drops (ν := ν) (A := path F hc hp)
    (a := fun n => depthPair ν F F n n) ?_).1
  intro i j n h
  exact depth_pair_eq ν hf hf (i := i) (j := j) (k := n) (l := n) (by omega)

end StressTensor.Pointwise.Lattice
end
