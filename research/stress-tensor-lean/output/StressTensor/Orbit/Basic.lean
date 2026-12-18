module

public import StressTensor.Separation.Basic
public import StressTensor.Orbit.Match
public import UniqueCFT.Lattice.Even.WickIntegral

/-! A mirrored pair is sampled by rounding its center once and applying
the exact coordinate reflections on the lattice. No choice at a tie in
the rounding rule can destroy the common orbit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory UniqueCFT UniqueCFT.Sampling QFTModel.Ising3D
open QFTInfra.Foundation StressTensor.Separation

variable {k : ℕ} {a : ℝ}

def orbitSite (g : Fin 4) (x : Site) : Site := fun i =>
  if (i = 0 ∧ (g = 1 ∨ g = 3)) ∨ (i = 1 ∧ (g = 2 ∨ g = 3)) then -x i else x i

@[simp] theorem orbitSite_apply (g : Fin 4) (x : Site) :
    latticePoint a (orbitSite g x) = act g (latticePoint a x) := by
  funext i
  simp only [latticePoint, act, orbitSite]
  split <;> simp

theorem act_norm (g : Fin 4) (x : Point 2) : ‖act g x‖ = ‖x‖ := by
  have hl (u : Point 2) : ‖act g u‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [Real.norm_eq_abs, act_abs] using norm_le_pi_norm u i
  exact le_antisymm (hl _) (by simpa only [act_twice] using hl (act g x))

theorem act_distance (g : Fin 4) (x y : Point 2) :
    ‖act g x - act g y‖ = ‖x - y‖ := by
  conv_rhs => rw [← act_norm g (x-y)]
  congr 1
  ext i
  simp only [act, Pi.sub_apply]
  split <;> ring

theorem continuous_act (g : Fin 4) : Continuous (act g) :=
  (show Isometry (act g) from Isometry.of_dist_eq fun x y =>
    by rw [dist_eq_norm, dist_eq_norm, act_distance]).continuous

def reflectedGrid (P : Grid a) (g : Fin 4) : Grid a where
  site x := orbitSite g (P.site (act g x))
  measurable := (measurable_of_countable (orbitSite g)).comp
    (P.measurable.comp (continuous_act g).measurable)
  close x := by
    rw [orbitSite_apply]
    have h := act_distance g (latticePoint a (P.site (act g x))) (act g x)
    rw [act_twice] at h
    exact h.trans_le (P.close _)

@[simp] theorem reflectedGrid_act (P : Grid a) (g : Fin 4) (x : Point 2) :
    (reflectedGrid P g).site (act g x) = orbitSite g (P.site x) := by
  simp only [reflectedGrid, act_twice]

abbrev Branch (k : ℕ) := PairLabel k → Fin 4

/-- Choose one summand of each orbit sum. -/
def branch (d g : Fin k → Fin 4) : Branch k :=
  fun i => if i.2 = 0 then g i.1 else op (g i.1) (d i.1)

def position (b : Branch k) (x : Config 2 k) (i : PairLabel k) : Point 2 :=
  act (b i) (x i.1)

def sites (b : Branch k) (P : Grid a) (x : Config 2 k) (i : PairLabel k) : Site :=
  orbitSite (b i) (P.site (x i.1))

/-- Uniform separation across the supports, including the two copies
needed for a square. Only the same branch at the same label can collide. -/
def Gap (W : Config 2 k → ℝ) (b : Branch k) (δ : ℝ) : Prop :=
  ∀ x y, W x ≠ 0 → W y ≠ 0 → ∀ i j, i ≠ j → δ ≤ ‖position b y j - position b x i‖

def density (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (b : Branch k) (x : Config 2 k) (σ : SpinConfiguration) : ℝ :=
  spinProduct ν p a (sites b P x) σ

theorem density_eq (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (b : Branch k) (x : Config 2 k) (σ : SpinConfiguration) :
    density ν p P b x σ =
      ∏ i : Fin k, ∏ h : Fin 2, spinValue σ (orbitSite (b (i,h)) (P.site (x i))) /
        normalization ν p a := by
  rw [density, spinProduct, Fintype.prod_prod_type]
  rfl

/-- A common physical volume window, with a weight on the k centers. -/
def average (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (b : Branch k) (R : ℝ) (W : Config 2 k → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∫ x, W x * density ν p P b x σ ∂configurationVolume R k

end StressTensor.Orbit
end
