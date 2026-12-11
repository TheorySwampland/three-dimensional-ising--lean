module

public import NonzeroQFT.MirrorLimit
public import NonzeroQFT.SelectionGibbs

/-! Real reflection pairings on the open side of a site mirror. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

open MeasureTheory

/-- Continuous real observables of the spins on the open positive side. -/
structure Observable (m : LatticeMirror) where
  obs : SpinConfiguration → ℝ
  cont : Continuous obs
  depends : ∀ σ τ, (∀ z : Site, 0 < m.height z → σ z = τ z) → obs σ = obs τ

namespace Observable

variable {m : LatticeMirror}

def spin (m : LatticeMirror) (x : Site) (hx : 0 < m.height x) : Observable m where
  obs σ := spinValue σ x
  cont := (continuous_of_discreteTopology
    (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp (continuous_apply x)
  depends σ τ h := by simp only [spinValue, h x hx]

def add (A B : Observable m) : Observable m where
  obs σ := A.obs σ + B.obs σ
  cont := A.cont.add B.cont
  depends σ τ h := by rw [A.depends σ τ h, B.depends σ τ h]

def sub (A B : Observable m) : Observable m where
  obs σ := A.obs σ - B.obs σ
  cont := A.cont.sub B.cont
  depends σ τ h := by rw [A.depends σ τ h, B.depends σ τ h]

def sum {ι : Type} (S : Finset ι) (A : ι → Observable m) : Observable m where
  obs σ := ∑ i ∈ S, (A i).obs σ
  cont := continuous_finsetSum _ fun i _ => (A i).cont
  depends σ τ h := Finset.sum_congr rfl fun i _ => (A i).depends σ τ h

/-- Real reflection pairing in the critical state. -/
def pair (ν : CriticalState) (A B : Observable m) : ℝ :=
  ∫ σ, A.obs (σ ∘ m.site) * B.obs σ ∂ν.val.toMeasure

variable (ν : CriticalState)

private theorem int_pair (A B : Observable m) :
    Integrable (fun σ => A.obs (σ ∘ m.site) * B.obs σ) ν.val.toMeasure := by
  have hc : Continuous (fun σ : SpinConfiguration => σ ∘ m.site) :=
    continuous_pi fun i => continuous_apply (m.site i)
  exact ((A.cont.comp hc).mul B.cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem pair_nonneg (A : Observable m) : 0 ≤ pair ν A A := by
  have hp := (ν.property.mirrorSpinReflectionPositive m (fun σ => (A.obs σ : ℂ))
    (Complex.continuous_ofReal.comp A.cont)
    (fun σ τ h => by rw [A.depends σ τ h])).2
  simpa only [Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re, pair] using hp

/-- The imaginary part of reflection positivity gives symmetry by polarization. -/
theorem pair_comm (A B : Observable m) : pair ν A B = pair ν B A := by
  let C (σ : SpinConfiguration) : ℂ := (A.obs σ : ℂ) + (B.obs σ : ℂ) * Complex.I
  have hc : Continuous C := (Complex.continuous_ofReal.comp A.cont).add
    ((Complex.continuous_ofReal.comp B.cont).mul continuous_const)
  have hr : Continuous (fun σ : SpinConfiguration => σ ∘ m.site) :=
    continuous_pi fun i => continuous_apply (m.site i)
  have hp := (ν.property.mirrorSpinReflectionPositive m C hc
    (fun σ τ h => by simp only [C, A.depends σ τ h, B.depends σ τ h])).1
  let f (σ : SpinConfiguration) := starRingEnd ℂ (C (σ ∘ m.site)) * C σ
  have hi : Integrable f ν.val.toMeasure :=
    ((Complex.continuous_conj.comp (hc.comp hr)).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (σ : SpinConfiguration) : RCLike.im (f σ) =
      A.obs (σ ∘ m.site) * B.obs σ - B.obs (σ ∘ m.site) * A.obs σ := by
    change (f σ).im = _
    simp [f, C, Complex.mul_im, sub_eq_add_neg]
  apply sub_eq_zero.mp
  unfold pair
  rw [← integral_sub (int_pair ν A B) (int_pair ν B A)]
  simpa only [he] using (integral_im hi).trans hp

theorem pair_sub_left (A B C : Observable m) :
    pair ν (A.sub B) C = pair ν A C - pair ν B C := by
  simp only [pair, sub, sub_mul, integral_sub (int_pair ν A C) (int_pair ν B C)]

theorem pair_sub_right (A B C : Observable m) :
    pair ν A (B.sub C) = pair ν A B - pair ν A C := by
  simp only [pair, sub, mul_sub, integral_sub (int_pair ν A B) (int_pair ν A C)]

theorem pair_sum {ι : Type} (S : Finset ι) (A B : ι → Observable m) :
    pair ν (sum S A) (sum S B) = ∑ i ∈ S, ∑ j ∈ S, pair ν (A i) (B j) := by
  simp only [pair, sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => int_pair ν (A i) (B j)))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum S (fun j _ => int_pair ν (A i) (B j))

theorem pair_spin (x y : Site) (hx : 0 < m.height x) (hy : 0 < m.height y) :
    pair ν (spin m x hx) (spin m y hy) = spinCorrelation ν (y - m.site x) :=
  ν.correlate _ _

theorem pair_le (A B : Observable m) :
    2 * pair ν A B ≤ pair ν A A + pair ν B B := by
  have hp := pair_nonneg ν (A.sub B)
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_comm ν B A] at hp
  linarith

theorem abs_pair_le (A B : Observable m) :
    2 * |pair ν A B| ≤ pair ν A A + pair ν B B := by
  have hp := pair_nonneg ν (A.add B)
  have hadd (a b c : Observable m) : pair ν (a.add b) c = pair ν a c + pair ν b c := by
    simp only [pair, add, add_mul, integral_add (int_pair ν a c) (int_pair ν b c)]
  rw [hadd, pair_comm ν A, pair_comm ν B, hadd, hadd, pair_comm ν B A] at hp
  rcases le_total 0 (pair ν A B) with h | h
  · rw [abs_of_nonneg h]
    exact pair_le ν A B
  · rw [abs_of_nonpos h]
    linarith

end Observable

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
